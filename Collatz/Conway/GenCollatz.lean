import Mathlib

/-!
# Generalized Collatz maps

A *generalized Collatz map* (in the sense of Conway, 1972) is a map `g : ℕ → ℕ` given by a
modulus `p > 0` and rational coefficients `a i`, `b i` for each residue class `i < p`, such that

  `g n = a (n % p) * n + b (n % p)`

and the right-hand side is always a natural number.  Conway's original maps have `b = 0`.
-/

namespace Conway

/-- A generalized Collatz map on `ℕ`. The coefficients are indexed by the residue `n % p`;
values of `a`, `b` at indices `≥ p` are irrelevant. -/
structure GenCollatz where
  /-- The modulus. -/
  p : ℕ
  p_pos : 0 < p
  /-- Multiplicative coefficient of each residue class. -/
  a : ℕ → ℚ
  /-- Additive coefficient of each residue class. -/
  b : ℕ → ℚ
  /-- The map keeps natural numbers natural. -/
  integral : ∀ n : ℕ, ∃ m : ℕ, (m : ℚ) = a (n % p) * n + b (n % p)

namespace GenCollatz

/-- The underlying function `ℕ → ℕ`. -/
noncomputable def toFun (g : GenCollatz) (n : ℕ) : ℕ := Classical.choose (g.integral n)

noncomputable instance : CoeFun GenCollatz (fun _ => ℕ → ℕ) := ⟨toFun⟩

theorem cast_apply (g : GenCollatz) (n : ℕ) :
    ((g n : ℕ) : ℚ) = g.a (n % g.p) * n + g.b (n % g.p) :=
  Classical.choose_spec (g.integral n)

theorem apply_eq {g : GenCollatz} {n m : ℕ}
    (h : (m : ℚ) = g.a (n % g.p) * n + g.b (n % g.p)) : g n = m := by
  have := (cast_apply g n).trans h.symm
  exact_mod_cast this

end GenCollatz

end Conway
