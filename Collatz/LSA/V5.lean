module

public import Collatz.LSA.V4

@[expose] public section


/-!
# Applegate–Lagarias tree search in the kernel, version 5: one certificate bit stream (no Mathlib)

Version 3 (`Collatz/LSA/V3.lean`, wrapped by version 4) extends, at every edge (class, child
digit), the frontier entries selected by a bit mask, and every selected entry is extended along its
whole even chain up to the band `T`; the certificate is a tree of length-prefixed fields that the
kernel decodes first. Version 5 (the design "X7" of the kernel-cost study) reads the certificate as
one bit stream `s` (least significant bit first), threaded through the check in
continuation-passing style:

* the frontier of a class holds only the entries used below it, in the order the check produces
  them (no band, no mask over a larger list);
* at an edge, per frontier entry: `0` skip it, `10` end of the edge (the remaining entries are
  skipped), `11` process it: jump to the first node of its even chain with an odd move; if that
  odd child closes the class (`e ≤ Q`) the edge is closed, else two bits per chain node:
  bit `0` take the odd child of this node (cons it onto the child's frontier), bit `1` go on to
  the next node of the chain;
* the cover tree: `1` = the class is split, followed by, for each child digit `0, 1, 2`, its edge
  and, if the child is open, the child's cover tree; `0` = not split (fails: an open class must be
  split).

The check of a leaf is the descent along its digits (one edge each; a closed edge ends the check
successfully) followed by the cover tree of the class reached. Every odd child taken is a valid
frontier entry whatever the stream says (`V2.EntOK`), and a class is closed only by an odd child
of ratio `≥ P/Q`, so any stream gives a sound check; a wrong stream can only make it fail.

As in version 4 the statement of a generated chunk theorem holds no list and no certificate:
`Ok P Q r m := ∃ n, chunkR P Q r m n = true` for one leaf `r mod 3^m` (`chunkR` computes the
digits from `r` and `m` and checks `r < 3^m`, `r % 3 ≠ 0`), proved by `ok_intro n (by decide
+kernel)`. One leaf per theorem: the kernel's caches grow within a declaration, so grouping
leaves (as version 4 does) makes the check slower.

Only raw recursors (`Nat.rec`, `Bool.rec`, `EL.rec`, `List.rec`) are used, as in version 2.

Soundness: `Collatz.LSA.V5.chunk_sound`, `chunkR_sound` and `ok_sound` in
`Collatz/LongStopAL5.lean`.
-/

namespace Collatz.LSA.V5

open Collatz.LSA.V2 (EL)

-- Recursors have no compiled code; these definitions are only evaluated by the kernel.
noncomputable section

/-- The even chain of a node with an odd move, from the node `y` (`y ≡ 2 (mod 9)` if `b`, `y ≡ 8`
otherwise) with `p` and `e = d + P`, at most `fuel` nodes: per node, bit `0` of `s` conses its odd
child `((2y - 1)/3, 2p, e - Q)` onto `acc`, bit `1` continues to the next node with an odd move
(`4y` from `y ≡ 2`, `16y` from `y ≡ 8`). At the end of the chain `k` continues with the rest of the
stream and the frontier. -/
def chainS (P Q : Nat) (fuel : Nat) :
    Nat → Nat → Nat → Bool → Nat → EL → (Nat → EL → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool → Nat → EL → (Nat → EL → Bool) → Bool)
    (fun _ _ _ _ s acc k => k s acc)
    (fun _ ih y p e b s acc k =>
      Bool.rec (motive := fun _ => Bool)
        (ih (Nat.shiftLeft y (Bool.rec (motive := fun _ => Nat) 4 2 b))
          (Nat.shiftLeft p (Bool.rec (motive := fun _ => Nat) 4 2 b))
          (Nat.add e (Bool.rec (motive := fun _ => Nat) (Nat.mul 4 P) (Nat.mul 2 P) b))
          (Bool.rec (motive := fun _ => Bool) true false b)
          (Nat.shiftRight s 2)
          (Bool.rec (motive := fun _ => EL) acc
            (EL.cons (Nat.div (Nat.sub (Nat.mul 2 y) 1) 3) (Nat.mul 2 p) (Nat.sub e Q) acc)
            (Nat.beq (Nat.land s 1) 1))
          k)
        (k (Nat.shiftRight s 2)
          (Bool.rec (motive := fun _ => EL) acc
            (EL.cons (Nat.div (Nat.sub (Nat.mul 2 y) 1) 3) (Nat.mul 2 p) (Nat.sub e Q) acc)
            (Nat.beq (Nat.land s 1) 1)))
        (Nat.beq (Nat.land s 2) 0))
    fuel

/-- The first node `y` with an odd move: if its odd child closes the class (`e ≤ Q`), continue
with `kc` (the edge is closed), else run its chain. -/
def start1 (P Q y p e : Nat) (b : Bool) (s : Nat) (acc : EL) (k : Nat → EL → Bool)
    (kc : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (chainS P Q 64 y p e b s acc k) (kc s) (Nat.ble e Q)

/-- The node `y` with residue `r = y % 9`: start its chain if `r ∈ {2, 8}`, else continue. -/
def startY (P Q y p e r s : Nat) (acc : EL) (k : Nat → EL → Bool) (kc : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (k s acc) (start1 P Q y p e false s acc k kc) (Nat.beq r 8))
    (start1 P Q y p e true s acc k kc) (Nat.beq r 2)

/-- The node `z` (with `p`, deficit `d`) moved `i` steps down its even chain. -/
def startI (P Q z p d i s : Nat) (acc : EL) (k : Nat → EL → Bool) (kc : Nat → Bool) : Bool :=
  startY P Q (Nat.shiftLeft z i) (Nat.shiftLeft p i) (Nat.add (Nat.add d P) (Nat.mul i P))
    (Nat.mod (Nat.shiftLeft z i) 9) s acc k kc

/-- The node `z` (with `p`, deficit `d`): jump by `i0 (z % 9)` (two bits per residue packed in
`51460`) to the first node of its even chain with an odd move. -/
def start (P Q z p d s : Nat) (acc : EL) (k : Nat → EL → Bool) (kc : Nat → Bool) : Bool :=
  startI P Q z p d (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4) s acc k kc

/-- The edge to the child `j` of the class with frontier `f`, reading the stream `s`: `kc`
continues (with the rest of the stream) after a closure, `ko` with the child's frontier. -/
def ext (P Q j : Nat) (f : EL) (s : Nat) (kc : Nat → Bool) (ko : Nat → EL → Bool) : Bool :=
  EL.rec (motive := fun _ => Nat → EL → Bool)
    (fun s acc => ko s acc)
    (fun x p d _ ih s acc =>
      Bool.rec (motive := fun _ => Bool) (ih (Nat.shiftRight s 1) acc)
        (Bool.rec (motive := fun _ => Bool) (ko (Nat.shiftRight s 2) acc)
          (start P Q (Nat.add x (Nat.mul (Nat.mul 3 j) p)) p d (Nat.shiftRight s 2) acc ih kc)
          (Nat.beq (Nat.land s 2) 2))
        (Nat.beq (Nat.land s 1) 1))
    f s EL.nil

/-- The cover tree of the class with frontier `f` (depth at most the fuel): the bit `1`, then the
three children in order, each closed by its edge or covered by its own tree; `k` continues with
the rest of the stream. The continuations are written out (no auxiliary definitions). -/
def cover (P Q : Nat) (fuel : Nat) : EL → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => EL → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false)
    (fun _ ih f s k =>
      Bool.rec (motive := fun _ => Bool) false
        (ext P Q 0 f (Nat.shiftRight s 1)
          (fun s1 => ext P Q 1 f s1
            (fun s2 => ext P Q 2 f s2 k (fun s3 g => ih g s3 k))
            (fun s2 g => ih g s2 (fun s3 => ext P Q 2 f s3 k (fun s4 g => ih g s4 k))))
          (fun s1 g => ih g s1 (fun s2 => ext P Q 1 f s2
            (fun s3 => ext P Q 2 f s3 k (fun s4 g => ih g s4 k))
            (fun s3 g => ih g s3 (fun s4 => ext P Q 2 f s4 k (fun s5 g => ih g s5 k))))))
        (Nat.beq (Nat.land s 1) 1))
    fuel

/-- Descend along the digits `js` (one edge each; a closure ends the check), then `cover`. -/
def desc (P Q : Nat) (js : List Nat) : EL → Nat → Bool :=
  List.rec (motive := fun _ => EL → Nat → Bool)
    (fun f s => cover P Q 64 f s (fun _ => true))
    (fun j _ ih f s => ext P Q j f s (fun _ => true) (fun s' g => ih g s'))
    js

/-- The check of the class with first digit `r0 ∈ {1, 2}` and further digits `js`, with the
certificate stream `n`. -/
def chunk (P Q r0 : Nat) (js : List Nat) (n : Nat) : Bool :=
  desc P Q js (EL.cons r0 1 0 EL.nil) n

/-- The check of the leaf class `r mod 3^m` (`r < 3^m`, `r % 3 ≠ 0`; else `false`): the digits
`r % 3` and `js = dg (m - 1) (r / 3)` as in `V4.chunkR`. -/
def chunkR (P Q r m n : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool)
      (chunk P Q (Nat.mod r 3) (V4.dg (Nat.sub m 1) (Nat.div r 3)) n)
      false (Nat.beq (Nat.mod r 3) 0))
    (Nat.blt r (Nat.pow 3 m))

/-- The statement of a generated chunk theorem: the leaf `r mod 3^m` passes the check for some
certificate stream. -/
@[reducible] def Ok (P Q r m : Nat) : Prop := ∃ n, chunkR P Q r m n = true

/-- `Ok` from a certificate stream that passes `chunkR`. -/
theorem ok_intro {P Q r m : Nat} (n : Nat) (h : chunkR P Q r m n = true) : Ok P Q r m :=
  ⟨n, h⟩

end

end Collatz.LSA.V5
