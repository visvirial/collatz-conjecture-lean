import Collatz.LSA.V2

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

Soundness: `Collatz.LSA.V3.chunk_sound` in `Collatz/LongStopAL3.lean`.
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

end

end Collatz.LSA.V3
