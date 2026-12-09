import Collatz.Conway.Undecidable

/-!
# The uniform problem: the map is part of the input

A generalized Collatz map is given to an algorithm as a finite list of integer triples
`(u, v, d)`, one per residue class modulo the list length `p`; it acts by
`n ↦ (u * n + v) / d` (integer division, truncated at `0`). Every `GenCollatz` has such a code,
so undecidability for the fixed map `conwayMap` gives undecidability of the uniform problem
"given a map and a start value, does the orbit reach `1`?".
-/

namespace Conway

/-- Evaluate a coded generalized Collatz map. The empty code is the identity. -/
def codeEval (c : List (ℤ × ℤ × ℕ)) (n : ℕ) : ℕ :=
  if c = [] then n else
    let e := c.getD (n % c.length) (1, 0, 1)
    ((e.1 * n + e.2.1) / (e.2.2 : ℤ)).toNat

namespace GenCollatz

/-- The code of a generalized Collatz map: common-denominator form of the coefficients. -/
def toCode (g : GenCollatz) : List (ℤ × ℤ × ℕ) :=
  (List.range g.p).map fun i =>
    ((g.a i).num * (g.b i).den, (g.b i).num * (g.a i).den, (g.a i).den * (g.b i).den)

theorem codeEval_toCode (g : GenCollatz) : codeEval g.toCode = g := by
  funext n
  have hp := g.p_pos
  have hne : g.toCode ≠ [] := by simp [toCode]; omega
  have hlen : g.toCode.length = g.p := by simp [toCode]
  have hi : n % g.p < g.p := Nat.mod_lt _ hp
  simp only [codeEval, hne, ite_false, hlen]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
  simp only [toCode, List.getElem_map, List.getElem_range]
  have h := cast_apply g n
  generalize g.a (n % g.p) = a at h ⊢
  generalize g.b (n % g.p) = b at h ⊢
  have hd : ((a.den * b.den : ℕ) : ℤ) ≠ 0 := by positivity
  have key : (a.num * b.den * n + b.num * a.den : ℤ) = (g n : ℤ) * ((a.den * b.den : ℕ) : ℤ) := by
    have e1 := Rat.mul_den_eq_num a
    have e2 := Rat.mul_den_eq_num b
    have : ((a.num * b.den * n + b.num * a.den : ℤ) : ℚ) =
        (((g n : ℤ) * ((a.den * b.den : ℕ) : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [h]
      linear_combination (-((b.den : ℚ) * n)) * e1 - (a.den : ℚ) * e2
    exact_mod_cast this
  rw [key, Int.mul_ediv_cancel _ hd]
  simp

end GenCollatz

/-- If reaching `1` is undecidable for one map, the uniform problem is undecidable. -/
theorem uniform_undecidable_of (g : GenCollatz)
    (hg : ¬ComputablePred fun n : ℕ => ∃ k, g^[k] n = 1) :
    ¬ComputablePred fun x : List (ℤ × ℤ × ℕ) × ℕ => ∃ k, (codeEval x.1)^[k] x.2 = 1 := by
  intro hc
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 hc
  apply hg
  refine ComputablePred.computable_iff.2
    ⟨fun n => f (g.toCode, n), hf.comp ((Computable.const _).pair Computable.id), ?_⟩
  funext n
  have h := congrFun hfe (g.toCode, n)
  simp only [GenCollatz.codeEval_toCode] at h
  exact h

/-- **Conway (1972), uniform form.** No algorithm decides, given a generalized Collatz map (as a
finite list of integer coefficient triples) and a start value, whether the orbit reaches `1`. -/
theorem genCollatz_reach_one_undecidable :
    ¬ComputablePred fun x : List (ℤ × ℤ × ℕ) × ℕ => ∃ k, (codeEval x.1)^[k] x.2 = 1 :=
  uniform_undecidable_of conwayMap conwayMap_undecidable

end Conway
