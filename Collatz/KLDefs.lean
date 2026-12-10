module

public import Collatz.Defs

@[expose] public section

/-!
# Computational definitions for the Krasikov–Lagarias difference form (no Mathlib)

The row check of `Collatz/KrasikovKL.lean`, written with `Nat` primitives only, so that the
generated table and piece modules import nothing beyond core Lean and `decide +kernel`
evaluates the rows with the kernel's GMP-accelerated `Nat` operations.

Weights `W i` live on the indices `i < 3 * M2`; the index `i` stands for the residues
`m ≡ 3i + 2 (mod 9 * M2)`. Row `i` reads (with `N = 3 * M2`, `y = (4i + 2) % N`)

* `i ≡ 1 (mod 3)`: `Q * W i ≤ A * W y`;
* `i ≡ 0 (mod 3)`: `Q * W i ≤ A * W y + B1 * aux (y / 3)`;
* `i ≡ 2 (mod 3)`: `Q * W i ≤ A * W y + B3 * aux (((2i + 1) % N) / 3)`;

where `aux u = min (W u) (min (W (u + M2)) (W (u + 2 M2)))` is the least of the three lifts.
-/

namespace Collatz

/-- Entry `r` of a table packed with `w` bits per entry. -/
def klTab (B w r : Nat) : Nat := Nat.mod (Nat.shiftRight B (Nat.mul w r)) (Nat.pow 2 w)

/-- The minimum of two numbers. -/
def klMin (a b : Nat) : Nat := cond (Nat.ble a b) a b

/-- The least weight among the three lifts `u`, `u + M2`, `u + 2 M2` of an index mod `M2`. -/
def klAux (W : Nat → Nat) (M2 u : Nat) : Nat :=
  klMin (W u) (klMin (W (Nat.add u M2)) (W (Nat.add u (Nat.add M2 M2))))

/-- Row `i` of the difference system, as a `Bool`. -/
def klRow (W : Nat → Nat) (M2 A B1 B3 Q i : Nat) : Bool :=
  let N := Nat.mul 3 M2
  let y := Nat.mod (Nat.add (Nat.mul 4 i) 2) N
  let base := Nat.mul A (W y)
  let r := Nat.mod i 3
  Nat.ble (Nat.mul Q (W i))
    (cond (Nat.beq r 1) base
      (cond (Nat.beq r 0) (Nat.add base (Nat.mul B1 (klAux W M2 (Nat.div y 3))))
        (Nat.add base
          (Nat.mul B3 (klAux W M2 (Nat.div (Nat.mod (Nat.add (Nat.mul 2 i) 1) N) 3))))))

/-- `kall` as a statement (core-only copy of `kall_spec`). -/
theorem klAll_spec {f : Nat → Bool} : ∀ {n : Nat}, kall f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have e : kall f (n + 1) = (f n && kall f n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i n with hi' | hi'
    · exact klAll_spec h.2 i hi'
    · have : i = n := by omega
      subst this
      exact h.1

theorem klAllFrom_spec {f : Nat → Bool} {lo len : Nat} (h : kallFrom f lo len = true) :
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
  intro i h1 h2
  have := klAll_spec h (i - lo) (by omega)
  have e : lo + (i - lo) = i := by omega
  rwa [e] at this

/-- Two consecutive ranges (core-only copy of `kallFrom_append`, for the generated modules). -/
theorem klAppend {f : Nat → Bool} {lo l1 l2 : Nat} (h1 : kallFrom f lo l1 = true)
    (h2 : kallFrom f (lo + l1) l2 = true) : kallFrom f lo (l1 + l2) = true := by
  have s1 := klAllFrom_spec h1
  have s2 := klAllFrom_spec h2
  unfold kallFrom
  suffices ∀ n, n ≤ l1 + l2 → kall (fun i => f (lo + i)) n = true from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have e : kall (fun i => f (lo + i)) (n + 1) = (f (lo + n) && kall (fun i => f (lo + i)) n) :=
      rfl
    rw [e, Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rcases Nat.lt_or_ge n l1 with h | h
    · exact s1 _ (by omega) (by omega)
    · exact s2 _ (by omega) (by omega)

end Collatz
