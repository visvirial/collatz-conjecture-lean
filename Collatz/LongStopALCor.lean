module

public import Collatz.LongStopAL
public import Collatz.LSA.Claims

@[expose] public section


/-!
# The Applegate–Lagarias lower bound in the paper's form

Applegate and Lagarias (Math. Comp. 72 (2003), Thm 1.1) count the total stopping time
`σ∞(n)` in iterations of the `3x+1` function `T(n) = n/2` or `(3n+1)/2` (our `kstepT`) and prove
that infinitely many `n` have `σ∞(n) > 6.14316 log n`, with no additive constant.
`Collatz.LSA.long_stopping_AL` gives, from a covering of the `3`-adic units with ratio `P/Q`,
`σ(n) ≥ γ log n - c` with `γ = Q / (Q log 2 - P log 3)`. Here the constant is removed honestly:
the backward chain is started at `31` (instead of `4`), whose own trajectory is long,
`σ_T(31) = 67 > γ log 31` for every `γ < 19.5`. This gives, for the exact real `γ`:

* `al_paper_T`: infinitely many `n` with `γ log n < σ_T(n)` (`T`-steps, the paper's count);
* `al_paper_C`: infinitely many `n` with `γ_C log n < σ_C(n)` in standard Collatz steps
  (`n ↦ n/2`, `3n+1`), `γ_C = (P + Q) / (Q log 2 - P log 3)` (each odd `T`-step is two steps);
* `al_paper`: both, under the simple side condition `0 < Q`, `2P ≤ Q` (all ratios used, e.g.
  `14/29`, `15/31`, `28/59`);
* numeric forms for the ratios `14/29` (`6.14316`, the paper's constant), `15/31`, `28/59`.

All theorems take the coverage hypothesis `ALCover P Q` (the output of
`units_of_covered c_1_1 c_1_2` of a generated `Final` module), so they apply to every ratio.
-/

namespace Collatz.LSA

open Collatz

/-- Every `3`-adic unit ends a path of ratio `≥ P/Q` from a unit (the hypothesis of
`long_stopping_AL`). -/
def ALCover (P Q : ℕ) : Prop :=
  ∀ a, a % 3 ≠ 0 → ∃ n k, 0 < k ∧ kstepT^[k] n = a ∧ n % 3 ≠ 0 ∧ P * k ≤ Q * oddCount k n

/-- `t` is the total stopping time of `n` for `T = kstepT`: `T^t n = 1`, and earlier iterates
differ from `1`. -/
def IsTotalStopT (n t : ℕ) : Prop := kstepT^[t] n = 1 ∧ ∀ i < t, kstepT^[i] n ≠ 1

/-- `t` is the total stopping time of `n` for the standard Collatz map `step`. -/
def IsTotalStop (n t : ℕ) : Prop := step^[t] n = 1 ∧ ∀ i < t, step^[i] n ≠ 1

/-- `γ(P/Q) = Q / (Q log 2 - P log 3) = 1 / (log 2 - (P/Q) log 3)`. -/
noncomputable def alGamma (P Q : ℕ) : ℝ := Q / (Q * Real.log 2 - P * Real.log 3)

/-- The constant for standard Collatz steps, `(P + Q) / (Q log 2 - P log 3)`. -/
noncomputable def alGammaC (P Q : ℕ) : ℝ := (P + Q) / (Q * Real.log 2 - P * Real.log 3)

lemma IsTotalStopT.unique {n t t' : ℕ} (h : IsTotalStopT n t) (h' : IsTotalStopT n t') :
    t = t' := by
  rcases lt_trichotomy t t' with hl | he | hl
  · exact absurd h.1 (h'.2 t hl)
  · exact he
  · exact absurd h'.1 (h.2 t' hl)

lemma IsTotalStop.unique {n t t' : ℕ} (h : IsTotalStop n t) (h' : IsTotalStop n t') :
    t = t' := by
  rcases lt_trichotomy t t' with hl | he | hl
  · exact absurd h.1 (h'.2 t hl)
  · exact he
  · exact absurd h'.1 (h.2 t' hl)

/-! ## `T`-steps and standard steps -/

/-- `k` steps of `T` are exactly `k + oddCount k x` standard steps. -/
lemma step_iterate_kstepT : ∀ k x, step^[k + oddCount k x] x = kstepT^[k] x
  | 0, x => by simp [oddCount]
  | k + 1, x => by
    rw [oddCount_succ', Function.iterate_succ_apply,
      show k + 1 + (x % 2 + oddCount k (kstepT x)) = k + oddCount k (kstepT x) + (1 + x % 2) by
        ring, Function.iterate_add_apply, ← step_iterate_kstepT k (kstepT x)]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h]; simp [kstepT, step_even h, h]
    · rw [h]
      have h2 : (3 * x + 1) % 2 = 0 := by omega
      simp [kstepT, h, step_odd h, step_even h2]

/-- The standard trajectory between `T`-iterates avoids `1` if the `T`-iterates do. -/
lemma step_iterate_ne_one : ∀ k x, (∀ j < k, kstepT^[j] x ≠ 1) →
    ∀ i < k + oddCount k x, step^[i] x ≠ 1
  | 0, x, _, i, hi => by simp [oddCount] at hi
  | k + 1, x, hx, i, hi => by
    rw [oddCount_succ'] at hi
    have hx0 : x ≠ 1 := hx 0 (by omega)
    have hT : ∀ j < k, kstepT^[j] (kstepT x) ≠ 1 := fun j hj => by
      rw [← Function.iterate_succ_apply]; exact hx (j + 1) (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hx0
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h] at hi
      have e : step^[i] x = step^[i - 1] (kstepT x) := by
        rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply, Nat.add_sub_cancel]
        simp [kstepT, step_even h, h]
      rw [e]
      exact step_iterate_ne_one k (kstepT x) hT (i - 1) (by omega)
    · rw [h] at hi
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · rw [show i = 1 by omega, Function.iterate_one, step_odd h]; omega
      · have h2 : (3 * x + 1) % 2 = 0 := by omega
        have e : step^[i] x = step^[i - 2] (kstepT x) := by
          rw [show i = (i - 2) + 1 + 1 by omega, Function.iterate_succ_apply,
            Function.iterate_succ_apply, show i - 2 + 1 + 1 - 2 = i - 2 by omega]
          simp [kstepT, step_odd h, step_even h2, h]
        rw [e]
        exact step_iterate_ne_one k (kstepT x) hT (i - 2) (by omega)

/-- A `T`-total stopping time `t` is a standard total stopping time `t + oddCount t n`. -/
lemma IsTotalStopT.toC {n t : ℕ} (h : IsTotalStopT n t) : IsTotalStop n (t + oddCount t n) :=
  ⟨by rw [step_iterate_kstepT, h.1], step_iterate_ne_one t n h.2⟩

/-! ## The backward chain ending at `31` -/

lemma backward_to {P Q a : ℕ} (hc : ALCover P Q) (ha : a % 3 ≠ 0) :
    ∀ N, ∃ n L, N ≤ L ∧ n % 3 ≠ 0 ∧ kstepT^[L] n = a ∧ P * L ≤ Q * oddCount L n
  | 0 => ⟨a, 0, le_rfl, ha, rfl, by simp [oddCount]⟩
  | N + 1 => by
    obtain ⟨n, L, hN, hn3, hT, hP⟩ := backward_to hc ha N
    obtain ⟨n', k, hk, hT', hn3', hP'⟩ := hc n hn3
    refine ⟨n', k + L, by omega, hn3', ?_, ?_⟩
    · rw [Nat.add_comm, Function.iterate_add_apply, hT', hT]
    · rw [oddCount_add, hT', Nat.mul_add, Nat.mul_add]; omega

lemma T31_stop : kstepT^[67] 31 = 1 := by decide +kernel
lemma T31_ne : ∀ i < 67, kstepT^[i] 31 ≠ 1 := by decide +kernel
lemma T31_odd : oddCount 67 31 = 39 := by decide +kernel

/-- The core: for every `N` some `n` has `T`-total stopping time `t = L + 67 ≥ N` with
`oddCount t n = s + 39`, `P L ≤ Q s` and `3^s n ≤ 2^L 31`. -/
lemma chain31 {P Q : ℕ} (hc : ALCover P Q) (N : ℕ) : ∃ n L s, N ≤ L ∧ 1 ≤ n ∧
    IsTotalStopT n (L + 67) ∧ oddCount (L + 67) n = s + 39 ∧ P * L ≤ Q * s ∧
    3 ^ s * n ≤ 2 ^ L * 31 := by
  obtain ⟨n, L, hN, -, hT, hP⟩ := backward_to hc (a := 31) (by norm_num) N
  have hstop : kstepT^[L + 67] n = 1 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hT, T31_stop]
  have hne : ∀ i < L + 67, kstepT^[i] n ≠ 1 := by
    intro i hi h1
    rcases Nat.lt_or_ge i L with hiL | hiL
    · have : kstepT^[L] n = kstepT^[L - i] 1 := by
        rw [← h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hiL.le]
      rw [hT] at this
      rcases iterate_one_mem (L - i) with h | h <;> omega
    · have : kstepT^[i] n = kstepT^[i - L] 31 := by
        rw [← hT, ← Function.iterate_add_apply, Nat.sub_add_cancel hiL]
      exact T31_ne (i - L) (by omega) (this ▸ h1)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : kstepT^[L + 67] 0 = 0 := Function.iterate_fixed rfl _
      omega
    · exact h0
  refine ⟨n, L, oddCount L n, hN, hn, ⟨hstop, hne⟩, ?_, hP, ?_⟩
  · rw [oddCount_add, hT, T31_odd]
  · have := iterate_lower n L
    rwa [hT] at this

/-- From `∀ N, ∃ n t, N ≤ t ∧ R n t ∧ B n t` with `R n` single-valued, the set of `n` having some
`t` with `R n t ∧ B n t` is infinite. -/
lemma infinite_of_unbounded {R : ℕ → ℕ → Prop} {B : ℕ → ℕ → Prop}
    (hu : ∀ n t t', R n t → R n t' → t = t') (h : ∀ N, ∃ n t, N ≤ t ∧ R n t ∧ B n t) :
    {n | ∃ t, R n t ∧ B n t}.Infinite := by
  intro hfin
  set S := {n | ∃ t, R n t ∧ B n t}
  have hU : (⋃ n ∈ S, {t | R n t}).Finite :=
    hfin.biUnion fun n _ => Set.Subsingleton.finite fun t ht t' ht' => hu n t t' ht ht'
  obtain ⟨M, hM⟩ := hU.bddAbove
  obtain ⟨n, t, hN, hR, hB⟩ := h (M + 1)
  have : t ∈ ⋃ n ∈ S, {t | R n t} := Set.mem_biUnion (x := n) ⟨t, hR, hB⟩ hR
  have := hM this
  omega

/-! ## The paper-form bounds -/

/-- **Applegate–Lagarias, paper form (`T`-steps).** If every unit is covered with ratio `P/Q` and
`γ log 31 < 67` (i.e. `Q log 31 < 67 (Q log 2 - P log 3)`), then infinitely many `n` have a
finite total stopping time `σ_T(n) > γ log n`, `γ = Q / (Q log 2 - P log 3)`. -/
theorem al_paper_T {P Q : ℕ} (hc : ALCover P Q)
    (hg : (Q : ℝ) * Real.log 31 < 67 * (Q * Real.log 2 - P * Real.log 3)) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ alGamma P Q * Real.log n < t}.Infinite := by
  refine infinite_of_unbounded (R := IsTotalStopT)
    (B := fun n t => alGamma P Q * Real.log n < (t : ℝ)) (fun n t t' h h' => h.unique h') ?_
  intro N
  obtain ⟨n, L, s, hN, hn, hst, -, hP, hsize⟩ := chain31 hc N
  refine ⟨n, L + 67, by omega, hst, ?_⟩
  set D : ℝ := Q * Real.log 2 - P * Real.log 3
  have hl31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by
    have : (0 : ℝ) ≤ Q * Real.log 31 := by positivity
    linarith
  have hsR : ((3 : ℝ) ^ s * n) ≤ 2 ^ L * 31 := by exact_mod_cast hsize
  have hl := Real.log_le_log (by positivity) hsR
  rw [Real.log_mul (by positivity) (by exact_mod_cast (show n ≠ 0 by omega)), Real.log_pow,
    Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hl
  have hPR : (P * L : ℝ) ≤ Q * s := by exact_mod_cast hP
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hQ : (0 : ℝ) ≤ Q := by positivity
  have key : (Q : ℝ) * Real.log n < D * (L + 67 : ℕ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hPR h3.le, mul_le_mul_of_nonneg_left hl hQ]
  rw [alGamma, div_mul_eq_mul_div, div_lt_iff₀ hD]
  linarith

/-- **Applegate–Lagarias in standard Collatz steps.** Under the same covering, if
`γ_C log 31 < 106` (`(P + Q) log 31 < 106 (Q log 2 - P log 3)`), infinitely many `n` have a
finite total stopping time `σ(n) > γ_C log n` for the map `n ↦ n/2`, `3n+1`, where
`γ_C = (P + Q) / (Q log 2 - P log 3)`. -/
theorem al_paper_C {P Q : ℕ} (hc : ALCover P Q)
    (hg : ((P : ℝ) + Q) * Real.log 31 < 106 * (Q * Real.log 2 - P * Real.log 3)) :
    {n : ℕ | ∃ t, IsTotalStop n t ∧ alGammaC P Q * Real.log n < t}.Infinite := by
  refine infinite_of_unbounded (R := IsTotalStop)
    (B := fun n t => alGammaC P Q * Real.log n < (t : ℝ)) (fun n t t' h h' => h.unique h') ?_
  intro N
  obtain ⟨n, L, s, hN, hn, hst, hodd, hP, hsize⟩ := chain31 hc N
  refine ⟨n, L + 67 + oddCount (L + 67) n, by omega, hst.toC, ?_⟩
  rw [hodd]
  set D : ℝ := Q * Real.log 2 - P * Real.log 3
  have hl31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by
    have : (0 : ℝ) ≤ (P + Q) * Real.log 31 := by positivity
    linarith
  have hsR : ((3 : ℝ) ^ s * n) ≤ 2 ^ L * 31 := by exact_mod_cast hsize
  have hl := Real.log_le_log (by positivity) hsR
  rw [Real.log_mul (by positivity) (by exact_mod_cast (show n ≠ 0 by omega)), Real.log_pow,
    Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hl
  have hPR : (P * L : ℝ) ≤ Q * s := by exact_mod_cast hP
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hPQ : (0 : ℝ) ≤ P + Q := by positivity
  -- (P+Q)(L log 2 - s log 3) ≤ D (L + s), the difference being (Q s - P L)(log 2 + log 3)
  have hmid : ((P : ℝ) + Q) * (L * Real.log 2 - s * Real.log 3) ≤ D * (L + s) := by
    have : (0 : ℝ) ≤ (Q * s - P * L) * (Real.log 2 + Real.log 3) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have key : ((P : ℝ) + Q) * Real.log n < D * (L + 67 + (s + 39) : ℕ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl hPQ]
  rw [alGammaC, div_mul_eq_mul_div, div_lt_iff₀ hD]
  linarith

/-- The side conditions of `al_paper_T` and `al_paper_C` hold whenever `0 < Q` and `2P ≤ Q`. -/
lemma side_of_two_mul_le {P Q : ℕ} (hQ : 0 < Q) (h : 2 * P ≤ Q) :
    (Q : ℝ) * Real.log 31 < 67 * (Q * Real.log 2 - P * Real.log 3) ∧
      ((P : ℝ) + Q) * Real.log 31 < 106 * (Q * Real.log 2 - P * Real.log 3) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPR : (2 * P : ℝ) ≤ Q := by exact_mod_cast h
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h31 : Real.log 31 < 5 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h3' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl31 : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  norm_num at h2 h2' h3
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hPR h3'.le, mul_lt_mul_of_pos_left h31 hQR]
  · nlinarith [mul_le_mul_of_nonneg_right hPR h3'.le, mul_lt_mul_of_pos_left h31 hQR,
      mul_le_mul_of_nonneg_right hPR hl31]

/-- **Both paper-form bounds** for a covering with `0 < Q`, `2P ≤ Q`: infinitely many `n` with
`σ_T(n) > γ log n` (`T`-steps, as in Applegate–Lagarias), and infinitely many with
`σ(n) > γ_C log n` (standard steps). -/
theorem al_paper {P Q : ℕ} (hc : ALCover P Q) (hQ : 0 < Q) (h : 2 * P ≤ Q) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ alGamma P Q * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ alGammaC P Q * Real.log n < t}.Infinite :=
  ⟨al_paper_T hc (side_of_two_mul_le hQ h).1, al_paper_C hc (side_of_two_mul_le hQ h).2⟩

/-! ## Numeric constants -/

/-- Replace `γ` by any `c ≤ γ` (`log n ≥ 0`). -/
lemma infinite_mono {R : ℕ → ℕ → Prop} {c g : ℝ} (hcg : c ≤ g)
    (h : {n : ℕ | ∃ t, R n t ∧ g * Real.log n < t}.Infinite) :
    {n : ℕ | ∃ t, R n t ∧ c * Real.log n < t}.Infinite :=
  Set.Infinite.mono (fun n hn => by
    obtain ⟨t, hR, ht⟩ := hn
    exact ⟨t, hR, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcg (Real.log_natCast_nonneg n)) ht⟩) h

/-- `c ≤ γ(P/Q)` and `c_C ≤ γ_C(P/Q)` from rational bounds on `log 2` and `log 3`. -/
lemma gamma_ge {P Q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hD : (P : ℝ) * 1.0986122888 < Q * 0.6931471803)
    (h : c * (Q * 0.6931471808 - P * 1.0986122885) ≤ Q) : c ≤ alGamma P Q := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  have hP : (0 : ℝ) ≤ P := by positivity
  have hQ : (0 : ℝ) ≤ Q := by positivity
  have hDp : 0 < (Q : ℝ) * Real.log 2 - P * Real.log 3 := by nlinarith
  rw [alGamma, le_div_iff₀ hDp]
  nlinarith [mul_le_mul_of_nonneg_left h2'.le hQ, mul_le_mul_of_nonneg_left h3.le hP]

lemma gammaC_ge {P Q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hD : (P : ℝ) * 1.0986122888 < Q * 0.6931471803)
    (h : c * (Q * 0.6931471808 - P * 1.0986122885) ≤ P + Q) : c ≤ alGammaC P Q := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  have hP : (0 : ℝ) ≤ P := by positivity
  have hQ : (0 : ℝ) ≤ Q := by positivity
  have hDp : 0 < (Q : ℝ) * Real.log 2 - P * Real.log 3 := by nlinarith
  rw [alGammaC, le_div_iff₀ hDp]
  nlinarith [mul_le_mul_of_nonneg_left h2'.le hQ, mul_le_mul_of_nonneg_left h3.le hP]

theorem alGamma_14_29 : (6.14316 : ℝ) ≤ alGamma 14 29 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_14_29 : (9.10882 : ℝ) ≤ alGammaC 14 29 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_15_31 : (6.18962 : ℝ) ≤ alGamma 15 31 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_15_31 : (9.18460 : ℝ) ≤ alGammaC 15 31 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_28_59 : (5.82167 : ℝ) ≤ alGamma 28 59 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_28_59 : (8.58450 : ℝ) ≤ alGammaC 28 59 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_31_64 : (6.21091 : ℝ) ≤ alGamma 31 64 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_31_64 : (9.21932 : ℝ) ≤ alGammaC 31 64 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_20_41 : (6.35975 : ℝ) ≤ alGamma 20 41 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_20_41 : (9.46207 : ℝ) ≤ alGammaC 20 41 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_22_45 : (6.40829 : ℝ) ≤ alGamma 22 45 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_22_45 : (9.54123 : ℝ) ≤ alGammaC 22 45 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_24_49 : (6.44947 : ℝ) ≤ alGamma 24 49 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_24_49 : (9.60840 : ℝ) ≤ alGammaC 24 49 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGamma_26_53 : (6.48486 : ℝ) ≤ alGamma 26 53 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_26_53 : (9.66611 : ℝ) ≤ alGammaC 26 53 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)

/-- **Applegate–Lagarias 2003, Thm 1.1, as stated**, from a `14/29` covering: infinitely many `n`
have finite total stopping time `σ∞(n) > 6.14316 log n` (iterations of `T`); in standard Collatz
steps, infinitely many `n` have `σ(n) > 9.10882 log n`. -/
theorem al_paper_14_29 (hc : ALCover 14 29) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.14316 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.10882 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_14_29 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_14_29 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `15/31` covering: `σ_T(n) > 6.18962 log n`, `σ(n) > 9.18460 log n`. -/
theorem al_paper_15_31 (hc : ALCover 15 31) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.18962 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.18460 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_15_31 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_15_31 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `28/59` covering: `σ_T(n) > 5.82167 log n`, `σ(n) > 8.58450 log n`. -/
theorem al_paper_28_59 (hc : ALCover 28 59) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 5.82167 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 8.58450 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_28_59 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_28_59 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `31/64` covering: `σ_T(n) > 6.21091 log n`, `σ(n) > 9.21932 log n`. -/
theorem al_paper_31_64 (hc : ALCover 31 64) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.21091 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.21932 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_31_64 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_31_64 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `20/41` covering: `σ_T(n) > 6.35975 log n`, `σ(n) > 9.46207 log n`. -/
theorem al_paper_20_41 (hc : ALCover 20 41) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.35975 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.46207 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_20_41 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_20_41 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `22/45` covering: `σ_T(n) > 6.40829 log n`, `σ(n) > 9.54123 log n`. -/
theorem al_paper_22_45 (hc : ALCover 22 45) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.40829 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.54123 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_22_45 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_22_45 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `24/49` covering: `σ_T(n) > 6.44947 log n`, `σ(n) > 9.60840 log n`. -/
theorem al_paper_24_49 (hc : ALCover 24 49) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.44947 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.60840 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_24_49 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_24_49 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- The same from a `26/53` covering: `σ_T(n) > 6.48486 log n`, `σ(n) > 9.66611 log n`. -/
theorem al_paper_26_53 (hc : ALCover 26 53) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.48486 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.66611 * Real.log n < t}.Infinite :=
  ⟨infinite_mono alGamma_26_53 (al_paper hc (by norm_num) (by norm_num)).1,
    infinite_mono alGammaC_26_53 (al_paper hc (by norm_num) (by norm_num)).2⟩

/-- `γ(1/2) = 2 / log (4/3)`, the constant `γ₀ ≈ 6.95212` of the random-walk model. -/
theorem alGamma_1_2 : alGamma 1 2 = 2 / Real.log (4 / 3) := by
  have h : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [alGamma, h]; push_cast; ring_nf

/-- `γ_C(1/2) = 3 / log (4/3) ≈ 10.42818`. -/
theorem alGammaC_1_2 : alGammaC 1 2 = 3 / Real.log (4 / 3) := by
  have h : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [alGammaC, h]; push_cast; ring_nf

theorem alGamma_1_2_ge : (6.95211 : ℝ) ≤ alGamma 1 2 :=
  gamma_ge (by norm_num) (by norm_num) (by norm_num)
theorem alGammaC_1_2_ge : (10.42817 : ℝ) ≤ alGammaC 1 2 :=
  gammaC_ge (by norm_num) (by norm_num) (by norm_num)

/-- The same from a `1/2` covering, with the exact constants: `σ_T(n) > (2 / log (4/3)) log n`
(`2 / log (4/3) ≈ 6.95212`) and `σ(n) > (3 / log (4/3)) log n` for infinitely many `n`. Amano
(2021) proves `σ_T(n) ≥ (2 / log (4/3)) log n` infinitely often from a `1/2` certificate. -/
theorem al_paper_1_2 (hc : ALCover 1 2) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 2 / Real.log (4 / 3) * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 3 / Real.log (4 / 3) * Real.log n < t}.Infinite := by
  have h := al_paper hc (by norm_num) (by norm_num)
  rw [alGamma_1_2, alGammaC_1_2] at h
  exact h

/-- The `2/5` covering in `Collatz.LSA.long_stopping_AL_25` gives the paper form with
`γ = 5/(5 log 2 - 2 log 3) ≈ 3.94`. -/
theorem al_paper_25 :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ alGamma 2 5 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ alGammaC 2 5 * Real.log n < t}.Infinite :=
  al_paper (units_of_covered (chunk_sound (Or.inl rfl) (by simp) ex25_1)
    (chunk_sound (Or.inr rfl) (by simp) ex25_2)) (by norm_num) (by norm_num)

/-! The numeric paper forms are the hand-written claims of `Collatz/LSA/Claims.lean`; the
assembly checks the same for the generated `long_stopping_AL_<P>_<Q>_paper_num`. -/
example (hc : ALCover 28 59) : Claims.paperNum_28_59 := al_paper_28_59 hc
example (hc : ALCover 14 29) : Claims.paperNum_14_29 := al_paper_14_29 hc
example (hc : ALCover 15 31) : Claims.paperNum_15_31 := al_paper_15_31 hc
example (hc : ALCover 31 64) : Claims.paperNum_31_64 := al_paper_31_64 hc
example (hc : ALCover 20 41) : Claims.paperNum_20_41 := al_paper_20_41 hc
example (hc : ALCover 22 45) : Claims.paperNum_22_45 := al_paper_22_45 hc
example (hc : ALCover 24 49) : Claims.paperNum_24_49 := al_paper_24_49 hc
example (hc : ALCover 26 53) : Claims.paperNum_26_53 := al_paper_26_53 hc
example (hc : ALCover 1 2) : Claims.paperNum_1_2 := al_paper_1_2 hc

end Collatz.LSA

/--
info: 'Collatz.LSA.al_paper_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_T

/--
info: 'Collatz.LSA.al_paper_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_C

/--
info: 'Collatz.LSA.al_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper

/--
info: 'Collatz.LSA.al_paper_14_29' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_14_29

/--
info: 'Collatz.LSA.al_paper_15_31' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_15_31

/--
info: 'Collatz.LSA.al_paper_28_59' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_28_59

/--
info: 'Collatz.LSA.al_paper_31_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_31_64

/--
info: 'Collatz.LSA.al_paper_20_41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_20_41

/--
info: 'Collatz.LSA.al_paper_22_45' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_22_45

/--
info: 'Collatz.LSA.al_paper_24_49' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_24_49

/--
info: 'Collatz.LSA.al_paper_26_53' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_26_53

/--
info: 'Collatz.LSA.al_paper_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_1_2

/--
info: 'Collatz.LSA.al_paper_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.al_paper_25
