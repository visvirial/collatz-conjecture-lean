module


@[expose] public section

/-!
# Applegate–Lagarias tree search in the kernel, version 2 (no Mathlib)

The same search as `Collatz.LSA.chunk` (`Collatz/LSA/Basic.lean`, which stays unchanged so that
checks already made with it remain valid), rewritten so that the kernel evaluates it about
2.8 times faster. The search, the order of the entries and hence the per-level band hints are
exactly those of version 1 (and of the C mirror in `scripts/al_vec.c`); only the encoding
differs:

* only raw recursors (`Nat.rec`, `Bool.rec`, `Option.rec`, `EL.rec`, `List.rec`); no `cond`,
  `&&`, `||`, `match` auxiliaries, whose unfolding dominated the kernel time;
* frontier entries are the fields of a dedicated list type `EL` instead of `List (ℕ × ℕ × ℕ)`
  (no `Prod` projections);
* along the even chain of a node the residues mod `9` of the nodes with an odd move alternate
  `2, 8, 2, ...` (`4 · 2 ≡ 8`, `16 · 8 ≡ 2`), so the chain carries this as a `Bool` instead of
  recomputing `y % 9`;
* the chain carries `e = d + P` (the deficit after the odd move) and tests the closure `e ≤ Q`
  only at its first node: the deficits grow along the chain (`P > 0`), so a later node cannot
  close when the first does not. Skipping tests can only make the check fail, never succeed.

Soundness: `Collatz.LSA.V2.chunk_sound` in `Collatz/LongStopAL2.lean`.
-/

namespace Collatz.LSA.V2

-- Recursors have no compiled code; these definitions are only evaluated by the kernel.
noncomputable section

/-- A frontier: a list of entries `(x, p, d)`, the node `x` with step `3 p` and deficit `d`. -/
inductive EL where
  | nil : EL
  | cons (x p d : Nat) (t : EL) : EL

/-- The nodes of the even chain of a node with an odd move, from the node `y`
(`y ≡ 2 (mod 9)` if `b`, `y ≡ 8` otherwise) with `p` and `e = d + P`, at most `fuel` of them:
the odd children `((2y - 1)/3, 2p, e - Q)` with `e ≤ Q + T` consed onto `acc`. -/
def chain (P Q T : Nat) (fuel : Nat) : Nat → Nat → Nat → Bool → EL → EL :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool → EL → EL)
    (fun _ _ _ _ acc => acc)
    (fun _ ih y p e b acc =>
      Bool.rec (motive := fun _ => EL)
        acc
        (ih (Nat.shiftLeft y (Bool.rec (motive := fun _ => Nat) 4 2 b))
          (Nat.shiftLeft p (Bool.rec (motive := fun _ => Nat) 4 2 b))
          (Nat.add e (Bool.rec (motive := fun _ => Nat) (Nat.mul 4 P) (Nat.mul 2 P) b))
          (Bool.rec (motive := fun _ => Bool) true false b)
          (EL.cons (Nat.div (Nat.sub (Nat.mul 2 y) 1) 3) (Nat.mul 2 p) (Nat.sub e Q) acc))
        (Nat.ble e (Nat.add Q T)))
    fuel

/-- The first node `y` with an odd move: `none` if it closes the class (`e ≤ Q`). -/
def start1 (P Q T F y p e : Nat) (b : Bool) (acc : EL) : Option EL :=
  Bool.rec (motive := fun _ => Option EL) (some (chain P Q T F y p e b acc)) none (Nat.ble e Q)

/-- The node `z` (with `p`, deficit `d`): jump by `i0 (z % 9)` (two bits per residue packed in
`51460`) to the first node of its even chain with an odd move, if any. -/
def start (P Q T F z p d : Nat) (acc : EL) : Option EL :=
  Bool.rec (motive := fun _ => Option EL)
    (Bool.rec (motive := fun _ => Option EL) (some acc)
      (start1 P Q T F (Nat.shiftLeft z (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4))
        (Nat.shiftLeft p (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4))
        (Nat.add (Nat.add d P) (Nat.mul (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4) P))
        false acc)
      (Nat.beq (Nat.mod (Nat.shiftLeft z (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4)) 9) 8))
    (start1 P Q T F (Nat.shiftLeft z (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4))
      (Nat.shiftLeft p (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4))
      (Nat.add (Nat.add d P) (Nat.mul (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4) P))
      true acc)
    (Nat.beq (Nat.mod (Nat.shiftLeft z (Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4)) 9) 2)

/-- The frontier of the child `j`: `none` if the child class is closed. -/
def ext (P Q T F j : Nat) (f : EL) : Option EL :=
  EL.rec (motive := fun _ => EL → Option EL)
    (fun acc => some acc)
    (fun x p d _ ih acc => Option.rec (motive := fun _ => Option EL) none ih
      (start P Q T F (Nat.add x (Nat.mul (Nat.mul 3 j) p)) p d acc))
    f EL.nil

/-- The child `j` is closed, or its frontier passes the check `k`. -/
def child (P Q T F j : Nat) (f : EL) (k : EL → Bool) : Bool :=
  Option.rec (motive := fun _ => Bool) true k (ext P Q T F j f)

/-- `cover P Q F Ts f`: the frontier is nonempty and every child of the class is closed or
covered, with band `T` at the current level and `Ts` below. -/
def cover (P Q F : Nat) (Ts : List Nat) : EL → Bool :=
  List.rec (motive := fun _ => EL → Bool)
    (fun _ => false)
    (fun T _ ih f =>
      EL.rec (motive := fun _ => Bool) false
        (fun _ _ _ _ _ =>
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false (child P Q T F 2 f ih) (child P Q T F 1 f ih))
            (child P Q T F 0 f ih))
        f)
    Ts

/-- Descend from the root class along the digits `js`, then `cover`. -/
def desc (P Q F : Nat) (js : List Nat) : List Nat → EL → Bool :=
  List.rec (motive := fun _ => List Nat → EL → Bool)
    (fun Ts f => cover P Q F Ts f)
    (fun j _ ih Ts f =>
      List.rec (motive := fun _ => Bool) false (fun T Ts' _ => child P Q T F j f (ih Ts')) Ts)
    js

/-- The chunk for the class with first digit `r0 ∈ {1, 2}` and further digits `js`. -/
def chunk (P Q F r0 : Nat) (js Ts : List Nat) : Bool := desc P Q F js Ts (EL.cons r0 1 0 EL.nil)

end

end Collatz.LSA.V2
