module

public import Collatz.LSA.V2

@[expose] public section


/-!
# Applegate–Lagarias tree search in the kernel, version 3: certificate checking (no Mathlib)

Version 2 (`Collatz/LSA/V2.lean`) re-runs the search in the kernel: at every edge (class, child
digit) every entry of the frontier is extended, although about 93% of this work is spent on
entries that never lead to the closure of a class. Version 3 is given a *certificate*: at every
edge a bit mask selecting the entries of the frontier to extend (bit `i` = the `i`-th entry in
list order). On a closed child the mask selects one closing entry, on an open child the entries
whose descendants are used below. The masks are computed by `scripts/al_cert.c` from the
version 2 search.

The extension itself is version 2's `ext`, applied to the selected sublist `sel f m`. Every entry
of a frontier is a valid fact on its own (`V2.EntOK`), so any sublist of a valid frontier is
valid, and the coverage argument (`covered_split` at every inner node of the certificate tree,
closure of every leaf by `ext`) is unchanged. A wrong mask can only make a child fail to close
(its frontier then runs out of entries or of bands), never make the check succeed.

Soundness: `Collatz.LSA.V3.chunk_sound` in `Collatz/LongStopAL3.lean`. The generated modules use
`chunkN` (end of this file), which takes the certificate encoded as one number
(`chunkN_sound'`).
-/

namespace Collatz.LSA.V3

open Collatz.LSA.V2 (EL)

-- Recursors have no compiled code; these definitions are only evaluated by the kernel.
noncomputable section

/-- The certificate tree of a class: `leaf` = the class is not split (it must be closed by its
parent's extension), `node m0 m1 m2 c0 c1 c2` = the class is split into its three children, the
child `j` extending the entries selected by `mj`, with certificate `cj`. -/
inductive CT where
  | leaf : CT
  | node (m0 m1 m2 : Nat) (c0 c1 c2 : CT) : CT

/-- The entries of `f` selected by the bit mask `m` (bit `i` for the `i`-th entry); stops at the
first `m = 0`. -/
def sel : EL → Nat → EL :=
  EL.rec (motive := fun _ => Nat → EL)
    (fun _ => EL.nil)
    (fun x p d _ ih m =>
      Bool.rec (motive := fun _ => EL)
        (Bool.rec (motive := fun _ => EL) (ih (Nat.shiftRight m 1))
          (EL.cons x p d (ih (Nat.shiftRight m 1))) (Nat.beq (Nat.land m 1) 1))
        EL.nil (Nat.beq m 0))

/-- `cover P Q F Ts c f`: every child of the class is closed or covered, following the
certificate `c`, with band `T` at the current level and `Ts` below. -/
def cover (P Q F : Nat) (Ts : List Nat) : CT → EL → Bool :=
  List.rec (motive := fun _ => CT → EL → Bool)
    (fun _ _ => false)
    (fun T _ ih c f =>
      CT.rec (motive := fun _ => Bool) false
        (fun m0 m1 m2 c0 c1 c2 _ _ _ =>
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (V2.child P Q T F 2 (sel f m2) (ih c2)) (V2.child P Q T F 1 (sel f m1) (ih c1)))
            (V2.child P Q T F 0 (sel f m0) (ih c0)))
        c)
    Ts

/-- Descend from the root class along the digits `js` (selecting with the masks `ms`), then
`cover` with the certificate `c`. -/
def desc (P Q F : Nat) (js : List Nat) : List Nat → List Nat → CT → EL → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → CT → EL → Bool)
    (fun Ts _ c f => cover P Q F Ts c f)
    (fun j _ ih Ts ms c f =>
      List.rec (motive := fun _ => Bool) false
        (fun T Ts' _ =>
          List.rec (motive := fun _ => Bool) false
            (fun m ms' _ => V2.child P Q T F j (sel f m) (ih Ts' ms' c)) ms)
        Ts)
    js

/-- The chunk for the class with first digit `r0 ∈ {1, 2}` and further digits `js`, bands `Ts`,
descent masks `ms` and certificate `c`. -/
def chunk (P Q F r0 : Nat) (js Ts ms : List Nat) (c : CT) : Bool :=
  desc P Q F js Ts ms c (EL.cons r0 1 0 EL.nil)

/-! ### Certificates as one natural number

A certificate written as a `CT` term and a list of masks takes about 14 kB per leaf in an
`.olean`, mostly expression nodes. `chunkN` takes the certificate as a single literal `n` (a
bignum, stored compactly) and decodes it in the kernel. `n` is a bit string (least significant
bit first) of *fields*: a field holding `v` is `b` (5 bits), then `w` (`b` bits), then `v` (`w`
bits), where `w` is the bit length of `v` and `b` that of `w`. Reading past the end gives zeros,
i.e. fields holding `0`. A tree `c` is encoded as `0` for `leaf`, and for `node m0 m1 m2 c0 c1 c2`
as the bit `1` followed by the fields `m0, m1, m2, ⟦c0⟧, ⟦c1⟧, ⟦c2⟧`. The certificate is the field
`⟦c⟧` followed by the fields of the descent masks (one per digit of `js`). The decoding is only
a way to compute the arguments of `chunk`: any `n` gives some certificate, so `chunkN` is sound
by `chunk_sound` (`chunkN_sound'` in `Collatz/LongStopAL3.lean`). -/

/-- The lowest `k` bits of `x`. -/
def lo (x k : Nat) : Nat := Nat.mod x (Nat.pow 2 k)
/-- The width of the value of the first field of `x`. -/
def fw (x : Nat) : Nat := lo (Nat.shiftRight x 5) (lo x 5)
/-- The number of header bits of the first field of `x`. -/
def fo (x : Nat) : Nat := Nat.add 5 (lo x 5)
/-- The value of the first field of `x`. -/
def fv (x : Nat) : Nat := lo (Nat.shiftRight x (fo x)) (fw x)
/-- `x` without its first field. -/
def fr (x : Nat) : Nat := Nat.shiftRight x (Nat.add (fo x) (fw x))

/-- Decode a tree, with depth at most the fuel. -/
def dct : Nat → Nat → CT :=
  Nat.rec (motive := fun _ => Nat → CT) (fun _ => CT.leaf)
    (fun _ ih x =>
      Bool.rec (motive := fun _ => CT)
        (CT.node (fv (Nat.shiftRight x 1)) (fv (fr (Nat.shiftRight x 1)))
          (fv (fr (fr (Nat.shiftRight x 1))))
          (ih (fv (fr (fr (fr (Nat.shiftRight x 1))))))
          (ih (fv (fr (fr (fr (fr (Nat.shiftRight x 1)))))))
          (ih (fv (fr (fr (fr (fr (fr (Nat.shiftRight x 1)))))))))
        CT.leaf (Nat.beq (lo x 1) 0))

/-- Decode one mask per digit of `js`. -/
def dms (js : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun _ _ ih x => List.cons (fv x) (ih (fr x))) js

/-- `chunk` with the certificate encoded as one number `n` (tree depth at most `64`). -/
def chunkN (P Q F r0 : Nat) (js Ts : List Nat) (n : Nat) : Bool :=
  chunk P Q F r0 js Ts (dms js (fr n)) (dct 64 (fv n))

end

end Collatz.LSA.V3
