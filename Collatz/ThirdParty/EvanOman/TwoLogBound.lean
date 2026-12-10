/-
Copyright (c) 2026 EvanOman. Released under the MIT license; see `THIRD_PARTY_NOTICES.md`.

This file is copied from the repository https://github.com/EvanOman/collatz-lean by EvanOman
(GitHub user `EvanOman`), commit `e7f1b6d32655d5ad95645935e9e2cba1e17658e3`, file
`Collatz/Theory/EffectiveIrrationality.lean`, lines 1-2121 (up to `two_log_power_bound_int`).

Changes made when copying (the proofs themselves are unchanged):
* the namespace `Collatz.Theory.EffectiveIrrationality` is renamed to `Collatz.ThirdParty.EvanOman`;
* the import of `Collatz.Wave3.TwoSidedCycles` is dropped (nothing below uses it);
* declarations that `two_log_power_bound` and `two_log_power_bound_int` do not depend on
  (the Pade/Hanson bounds for `log 2` and `log (3/2)` alone, the sharp kernel, and so on) are
  removed; the module docstring is replaced by the one below, and this header is added.
-/
import Mathlib

/-!
# EvanOman's Baker-free lower bound for `|S log 2 - K log 3|` (copied, see header)

`two_log_power_bound`: for all natural `S` and `K > 0`,

  `1 / (10^1300 K^600) ≤ |S log 2 - K log 3|`.

The proof uses signed moments of the explicit kernel `(x-6)^6 (x-8)^4 (x-9)^3 (x-7) / x^6` on
`[6, 8]` and `[8, 9]` (Rhin-type integrals giving simultaneous approximations to `log (4/3)` and
`log (9/8)`), the bound `lcm(1, ..., n) ≤ 4^n`, and a determinant criterion. It does not use
Baker's theory of linear forms in logarithms. `Collatz.CircuitFull` uses it to prove Steiner's
theorem in the form `Collatz.no_circuit`.

-/

/-! ## Criteria for effective irrationality -/

namespace Collatz.ThirdParty.EvanOman

/-- Subtracting two residuals with opposite signs cannot cancel either one
when the multipliers are at least one. -/
theorem max_abs_le_abs_sub_of_opposite {r s m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hop : r * s ≤ 0) : max |r| |s| ≤ |m * r - n * s| := by
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  rcases mul_nonpos_iff.mp hop with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rw [abs_of_nonneg hr, abs_of_nonpos hs, abs_of_nonneg (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hn₀ hs).trans (mul_nonneg hm₀ hr)))]
    apply max_le <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) hr,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hs, mul_nonneg hm₀ hr,
      mul_nonpos_of_nonneg_of_nonpos hn₀ hs]
  · rw [abs_of_nonpos hr, abs_of_nonneg hs, abs_of_nonpos (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hm₀ hr).trans (mul_nonneg hn₀ hs)))]
    apply max_le <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hr,
      mul_nonneg (sub_nonneg.mpr hn) hs, mul_nonneg hn₀ hs,
      mul_nonpos_of_nonneg_of_nonpos hm₀ hr]

/-- Simultaneous rational approximations with opposite residuals and an
exponential lower bound on the larger residual yield an explicit power bound
for differences of integer multiples. The two target coefficients may range
independently from `1` through `2*K`. -/
theorem effective_two_log_of_simultaneous {x y c D E ρ Q T : ℝ} {q a b : ℕ → ℤ}
    (hc : 0 < c) (hD : 0 < D) (hρ : 1 < ρ) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hcoef : ∀ i, |(q i : ℝ)| ≤ D * Q ^ i)
    (hupper : ∀ i, max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i| ≤ E / ρ ^ i)
    (hop : ∀ i, ((q i : ℝ) * x - a i) * ((q i : ℝ) * y - b i) ≤ 0)
    (hlower : ∀ i, c / T ^ i ≤ max |(q i : ℝ) * x - a i| |(q i : ℝ) * y - b i|)
    {m n K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmK : m ≤ 2*K) (hnK : n ≤ 2*K) :
    let B := Q*T
    let μ := Real.log B / Real.log ρ
    min (1/2) c / (D*B*(max 1 (8*E))^μ) * (K : ℝ)^(-μ) ≤ |m*x - n*y| := by
  let B := Q*T
  let μ := Real.log B / Real.log ρ
  let U := max 1 (8*E)
  let v := min (1/2) c
  change v / (D*B*U^μ) * (K:ℝ)^(-μ) ≤ _
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hQ hT
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hmn : (m:ℝ)+n ≤ 4*K := by exact_mod_cast (show m+n ≤ 4*K by omega)
  have hU : 1 ≤ U := le_max_left _ _
  have hE : 8*E ≤ U := le_max_right _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hKpos : (0:ℝ) < K := zero_lt_one.trans_le hK
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  have hμ : 0 ≤ μ := div_nonneg (Real.log_nonneg hB) (Real.log_nonneg hρ.le)
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hU hK) hρ
  let i := j+1
  let r : ℝ := q i*x - a i
  let s : ℝ := q i*y - b i
  let z : ℤ := m * a i - n * b i
  let w : ℝ := m*r - n*s
  let L : ℝ := m*x - n*y
  have he : (z:ℝ) + w = q i * L := by dsimp [z,w,r,s,L]; push_cast; ring
  have hub : max |r| |s| ≤ E / ρ^i := hupper i
  have hnonneg : 0 ≤ E / ρ^i := (abs_nonneg r).trans ((le_max_left _ _).trans hub)
  have hw : |w| ≤ 1/2 := calc
    _ ≤ |(m:ℝ)*r| + |(n:ℝ)*s| := abs_sub _ _
    _ = m*|r| + n*|s| := by simp only [abs_mul, Nat.abs_cast]
    _ ≤ m*(E/ρ^i) + n*(E/ρ^i) := add_le_add
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans hub) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left ((le_max_right ..).trans hub) (Nat.cast_nonneg _))
    _ = ((m:ℝ)+n)*(E/ρ^i) := by ring
    _ ≤ (4*K)*(E/ρ^i) := mul_le_mul_of_nonneg_right hmn hnonneg
    _ ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (pow_pos hρpos i)]
      have hb := (mul_le_mul_of_nonneg_right hE hKpos.le).trans hj'.le
      change 8*E*K ≤ ρ^i at hb
      linarith
  have hTi : 1 ≤ T^i := one_le_pow₀ hT
  have hTpos : 0 < T^i := zero_lt_one.trans_le hTi
  have hprod : v ≤ T^i * (|(q i : ℝ)| * |L|) := by
    rw [← abs_mul, ← he]
    by_cases hz : z = 0
    · rw [hz, Int.cast_zero, zero_add]
      have hlow := (hlower i).trans (max_abs_le_abs_sub_of_opposite hm' hn' (hop i))
      have hbig : c ≤ |w| * T ^ i := (div_le_iff₀ hTpos).mp hlow
      exact (min_le_right _ _).trans (by simpa only [mul_comm] using hbig)
    · have hunit : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
      have ht : |(z:ℝ)| ≤ |(z:ℝ)+w| + |w| := by
        simpa only [add_sub_cancel_right] using (abs_sub ((z:ℝ)+w) w)
      have hmarg : 1/2 ≤ |(z:ℝ)+w| := by linarith
      have hv : 0 ≤ v := le_min (by norm_num) hc.le
      exact (le_mul_of_one_le_left hv hTi).trans
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hmarg) hTpos.le)
  have hscale : (ρ ^ j) ^ μ = B ^ j := by
    rw [← Real.rpow_natCast_mul hρpos.le, mul_comm (j : ℝ) μ,
      Real.rpow_mul_natCast hρpos.le, show ρ ^ μ = B from
        Real.rpow_logb hρpos hρ.ne' hBpos]
  have hjB : B ^ j ≤ U ^ μ * (K:ℝ)^μ := by
    rw [← hscale, ← Real.mul_rpow hUpos.le hKpos.le]
    exact Real.rpow_le_rpow (pow_nonneg hρpos.le _) hj hμ
  have hb : T^i * |(q i:ℝ)| ≤ (D*B*U^μ)*(K:ℝ)^μ := calc
    _ ≤ T^i * (D*Q^i) := mul_le_mul_of_nonneg_left (hcoef i) hTpos.le
    _ = (D*B)*B^j := by rw [mul_left_comm, mul_comm (T^i), ← mul_pow]; simp [B,i,pow_succ]; ring
    _ ≤ (D*B)*(U^μ*(K:ℝ)^μ) := mul_le_mul_of_nonneg_left hjB (mul_nonneg hD.le hBpos.le)
    _ = _ := by ring
  have hfin := (mul_le_mul_of_nonneg_right hb (abs_nonneg L))
  rw [mul_assoc] at hfin
  rw [Real.rpow_neg hKpos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  change v ≤ |L| * _
  linarith only [hprod, hfin]

end Collatz.ThirdParty.EvanOman

/-! ## Uniform least-common-multiple estimates -/

namespace Collatz.ThirdParty.EvanOman
open Finset

/-- Each prime power between `m` and `m+k` produces a carry in the sum `m+k`. -/
theorem lcmUpto_add_dvd {m k : ℕ} (hk : k ≤ m) :
    Nat.lcmUpto (m + k) ∣ Nat.lcmUpto m * (m + k).choose k := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp_all
  have hn : m + k ≠ 0 := by omega
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_pos (by omega)).ne')).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  have sub : Ioc (p.log m) (p.log (m+k)) ⊆
      {i ∈ Ico 1 (p.log (m+k)+1) | p^i ≤ k % p^i + m % p^i} := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    have large := Nat.lt_pow_of_log_lt hp.one_lt hlo
    rw [mem_filter, mem_Ico, Nat.mod_eq_of_lt large, Nat.mod_eq_of_lt (hk.trans_lt large)]
    exact ⟨⟨by omega, by omega⟩, by simpa [add_comm] using Nat.pow_le_of_le_log hn hhi⟩
  have := card_le_card sub
  rw [Nat.card_Ioc] at this
  simp only [Nat.succ_eq_add_one] at *
  omega

/-- Elementary Chebyshev bound valid for every `n`, including `0`. -/
theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> decide
    rcases Nat.even_or_odd n with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hj' : n = j + j := by omega
      have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (lcmUpto_add_dvd (le_refl j))
      rw [hj']
      calc
        _ ≤ _ := h
        _ ≤ 4^j * 4^j := by
          gcongr
          · apply ih j; omega
          · simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow j
        _ = _ := (pow_add ..).symm
    · have hj' : n = (j+1)+j := by omega
      have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (lcmUpto_add_dvd (Nat.le_succ j))
      rw [hj']
      calc
        _ ≤ _ := h
        _ ≤ 4^(j+1) * 4^j := by
          gcongr
          · apply ih (j+1); omega
          · simpa [show j+1+j = 2*j+1 by omega] using Nat.choose_middle_le_pow j
        _ = _ := (pow_add ..).symm
end Collatz.ThirdParty.EvanOman

/-! ## Integrals with affine and Laurent denominators -/

namespace Collatz.ThirdParty.EvanOman
open Finset Polynomial MeasureTheory
open scoped Interval

/-- At an integer endpoint, the divisibility of a negative Laurent coefficient
clears its reciprocal power. -/
private theorem scaled_power_integral_value (a c : ℤ) (m j : ℕ) (ha : 0 < a)
    (hc : a^(m-j) ∣ c) :
    ∃ u : ℤ, (c : ℝ) * (a : ℝ)^((j : ℤ)-m) = u := by
  by_cases h : m ≤ j
  · refine ⟨c * a^(j-m), ?_⟩
    rw [← Int.ofNat_sub h, zpow_natCast]
    norm_cast
  · obtain ⟨u,hu⟩ := hc
    refine ⟨u, ?_⟩
    have he : (j : ℤ)-m = -(↑(m-j) : ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast, hu]
    push_cast
    have hne : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp

private theorem cleared_power_integral {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (D c : ℤ) (v : ℤ) (hd : v ≠ 0 → v ∣ D)
    (hc₁ : ∃ u : ℤ, (c : ℝ) * (a : ℝ)^v = u)
    (hc₂ : ∃ u : ℤ, (c : ℝ) * (b : ℝ)^v = u) :
    ∃ z : ℤ, (D : ℝ) * (∫ t in (a : ℝ)..b, (c : ℝ)*t^(v-1)) =
      (if v = 0 then (D : ℝ)*c*Real.log ((b : ℝ)/a) else 0) + z := by
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  rw [intervalIntegral.integral_const_mul]
  by_cases h : v = 0
  · refine ⟨0, ?_⟩
    simp [h, integral_inv_of_pos h₁ h₂, mul_assoc]
  obtain ⟨u,hu⟩ := hc₁
  obtain ⟨w,hw⟩ := hc₂
  obtain ⟨d,hd'⟩ := hd h
  refine ⟨d*(w-u), ?_⟩
  rw [integral_zpow (Or.inr ⟨by omega, Set.notMem_uIcc_of_lt h₁ h₂⟩), ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
    sub_add_cancel, zero_add, hd']
  push_cast
  have hv : (v : ℝ) ≠ 0 := by exact_mod_cast h
  rw [sub_add_cancel]
  field_simp
  linear_combination (d : ℝ)*hw - (d : ℝ)*hu

/-- Integrate an integer Laurent polynomial against `dx/x` between positive
integer endpoints. The logarithm coefficient is common to every interval.
The two endpoint divisibilities clear the negative powers. -/
theorem laurent_integral_cleared (P : ℤ[X]) {m n : ℕ} (hm : m ≤ n)
    (hdeg : P.natDegree ≤ m+n) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (ca : ∀ j, a^(m-j) ∣ P.coeff j) (cb : ∀ j, b^(m-j) ∣ P.coeff j) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℝ) *
      (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      (Nat.lcmUpto n : ℝ) * (P.coeff m : ℝ) * Real.log ((b : ℝ)/a) + z := by
  let D : ℤ := Nat.lcmUpto n
  let I := range (m+n+1)
  let F (j : ℕ) (x : ℝ) := (P.coeff j : ℝ) * x^((j : ℤ)-m-1)
  have hax : (0 : ℝ) < a := by exact_mod_cast ha
  have hbx : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos {x : ℝ} (hx : x ∈ [[(a : ℝ),b]]) : x ≠ 0 :=
    (lt_of_lt_of_le (lt_min hax hbx) hx.1).ne'
  have hsum : (∫ x in (a : ℝ)..b, aeval x P / x^(m+1)) =
      ∑ j ∈ I, ∫ x in (a : ℝ)..b, F j x := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [aeval_eq_sum_range' (show P.natDegree < m+n+1 by omega) x, sum_div]
      apply sum_congr rfl
      intro j _
      dsimp [F]
      rw [zpow_sub₀ (hpos hx), zpow_sub₀ (hpos hx)]
      simp only [zpow_one, zpow_natCast, zsmul_eq_mul, pow_succ]
      ring
    · intro j _
      exact (continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx ↦
        Or.inl (hpos hx)))).intervalIntegrable
  rw [hsum, Finset.mul_sum]
  have pieces (j : ℕ) (hj : j ∈ I) :
      ∃ z : ℤ, (Nat.lcmUpto n : ℝ) * (∫ x in (a : ℝ)..b, F j x) =
      (if j = m then (Nat.lcmUpto n : ℝ) * (P.coeff j : ℝ) * Real.log ((b : ℝ)/a)
        else 0) + z := by
    have hbound : j < m+n+1 := mem_range.mp hj
    have hd (hv : (j : ℤ)-m ≠ 0) : ((j : ℤ)-m) ∣ D := by
      have hn : ((j : ℤ)-m).natAbs ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) (by
        apply mem_Icc.mpr
        constructor
        · exact Int.natAbs_pos.mpr hv
        · have hle : |(j : ℤ)-m| ≤ n := abs_le.mpr ⟨by omega, by omega⟩
          rw [← Int.natCast_natAbs] at hle
          exact_mod_cast hle)
      apply Int.natAbs_dvd_natAbs.mp
      exact hn
    simpa [F, D, sub_eq_zero] using cleared_power_integral ha hb D (P.coeff j) ((j : ℤ)-m) hd
      (scaled_power_integral_value a _ m j ha (ca j)) (scaled_power_integral_value b _ m j hb (cb j))
  classical
  choose! z hz using pieces
  refine ⟨∑ j ∈ I, z j, ?_⟩
  rw [sum_congr rfl hz, sum_add_distrib]
  simp [I]
end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman
open Polynomial

/-- An integral change-of-variable witness propagates through powers and
arbitrary integer-polynomial factors. -/
theorem laurent_power_endpoint_dvd (P R T : ℤ[X]) {a : ℤ} (ha : a ≠ 0) {d : ℕ}
    (h : P.comp (C a * X) = C (a^d) * R) (k j : ℕ) :
    a^(d*k-j) ∣ (P^k*T).coeff j := by
  by_cases hj : j ≤ d*k
  · let U := R^k * T.comp (C a * X)
    have hpow : (P^k*T).comp (C a * X) = C (a^(d*k)) * U := by
      rw [mul_comp, pow_comp, h, mul_pow, ← C_pow, ← pow_mul, mul_assoc]
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff j) hpow
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at hc
    refine ⟨U.coeff j, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero j ha)
    rw [hc, show a^(d*k) = a^(d*k-j) * a^j by rw [← pow_add, Nat.sub_add_cancel hj] ]
    ring
  · simp [Nat.sub_eq_zero_of_le (by omega : d*k ≤ j)]

end Collatz.ThirdParty.EvanOman

/-! ## Individual logarithms -/

/-! ## Simultaneous moments and the polynomial two-log bound -/

namespace Collatz.ThirdParty.EvanOman

open Polynomial
open scoped Polynomial

/-- Numerator of the Laurent kernel on the two adjacent intervals. -/
noncomputable def twoLogNumerator : ℤ[X] :=
  (X - C 6)^6 * (X - C 8)^4 * (X - C 9)^3 * (X - C 7)

/-- Multiplication by the sign-changing linear factor separates the two residuals. -/
noncomputable def twoLogPolynomial (n : ℕ) : ℤ[X] :=
  twoLogNumerator^(2*n) * (X - C 8)

theorem twoLogPolynomial_degree (n : ℕ) : (twoLogPolynomial n).natDegree ≤ 12*n + (16*n+1) := by
  have hn : twoLogNumerator.natDegree ≤ 14 := by
    unfold twoLogNumerator
    compute_degree
  unfold twoLogPolynomial
  refine natDegree_mul_le.trans ?_
  have hp := natDegree_pow_le (p := twoLogNumerator) (n := 2*n)
  rw [natDegree_X_sub_C]
  nlinarith only [hp, mul_le_mul_of_nonneg_left hn (Nat.zero_le (2*n))]

/-- Rescaling the variable at any of the three endpoints clears the negative powers. -/
theorem twoLogNumerator_rescale {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) :
    ∃ R : ℤ[X], twoLogNumerator.comp (C a * X) = C (a^6) * R := by
  rcases ha with rfl | rfl | rfl
  · refine ⟨(X-1)^6 * (6*X-8)^4 * (6*X-9)^3 * (6*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(4*X-3)^6 * (X-1)^4 * (8*X-9)^3 * (8*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring
  · refine ⟨(3*X-2)^6 * (9*X-8)^4 * (X-1)^3 * (9*X-7), ?_⟩
    simp [twoLogNumerator, mul_comp, pow_comp, sub_comp]
    ring

private theorem coeff_mul_root_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (j : ℕ) : |(P * (X-C a)).coeff j| ≤ M * 10 := by
  rw [mul_sub, coeff_sub, coeff_mul_C]
  have hj := mul_le_mul (h j) ha (abs_nonneg a) ((abs_nonneg _).trans (h j))
  rw [← abs_mul] at hj
  cases j with
  | zero =>
    rw [coeff_mul_X_zero, zero_sub, abs_neg]
    linarith [((abs_nonneg _).trans (h 0))]
  | succ i =>
    rw [coeff_mul_X]
    linarith [abs_sub (P.coeff i) (P.coeff (i+1) * a), h i]

private theorem coeff_mul_root_pow_bound (P : ℤ[X]) {M a : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (ha : |a| ≤ 9) (k j : ℕ) : |(P * (X-C a)^k).coeff j| ≤ M * 10^k := by
  induction k generalizing j with
  | zero => simpa using h j
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact coeff_mul_root_bound _ ih ha j

private theorem coeff_mul_twoLogNumerator_bound (P : ℤ[X]) {M : ℤ} (h : ∀ j, |P.coeff j| ≤ M)
    (j : ℕ) : |(P * twoLogNumerator).coeff j| ≤ M * 10^14 := by
  have h₁ := coeff_mul_root_pow_bound P h (a := 6) (by decide) 6
  have h₂ := coeff_mul_root_pow_bound _ h₁ (a := 8) (by decide) 4
  have h₃ := coeff_mul_root_pow_bound _ h₂ (a := 9) (by decide) 3
  have h₄ := coeff_mul_root_bound _ h₃ (a := 7) (by decide) j
  simpa only [twoLogNumerator, mul_assoc, pow_succ, pow_zero, one_mul] using h₄

theorem twoLogPolynomial_coeff_bound (n j : ℕ) :
    |(twoLogPolynomial n).coeff j| ≤ 10 ^ (28*n+1 : ℕ) := by
  have h (k j : ℕ) : |(twoLogNumerator^k).coeff j| ≤ 10^(14*k : ℕ) := by
    induction k generalizing j with
    | zero => simp [coeff_one]; split <;> decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, pow_add]
      exact coeff_mul_twoLogNumerator_bound _ ih j
  unfold twoLogPolynomial
  rw [pow_succ, show 28*n = 14*(2*n) by omega]
  exact coeff_mul_root_bound _ (h _) (by decide) _

/-- One integer coefficient works at all three endpoints. -/
noncomputable def twoLogCoeff (n : ℕ) : ℤ :=
  (Nat.lcmUpto (16*n+1) : ℤ) * (twoLogPolynomial n).coeff (12*n)

theorem twoLogCoeff_bound (n : ℕ) :
    |(twoLogCoeff n : ℝ)| ≤ 40 * ((4 : ℝ)^16 * 10^28)^n := by
  have hn : (Nat.lcmUpto (16*n+1) : ℝ) ≤ 4^(16*n+1) := by exact_mod_cast lcmUpto_le_four_pow _
  have hc : |((twoLogPolynomial n).coeff (12*n) : ℝ)| ≤ 10^(28*n+1) := by
    exact_mod_cast twoLogPolynomial_coeff_bound n (12*n)
  simp only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  calc
    _ ≤ 4^(16*n+1) * (10 : ℝ)^(28*n+1) := mul_le_mul hn hc (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ, pow_succ, pow_mul, pow_mul]; ring

private theorem twoLog_endpoint {a : ℤ} (ha : a = 6 ∨ a = 8 ∨ a = 9) (n j : ℕ) :
    a^(12*n-j) ∣ (twoLogPolynomial n).coeff j := by
  obtain ⟨R, hR⟩ := twoLogNumerator_rescale ha
  have h := laurent_power_endpoint_dvd twoLogNumerator R (X-C 8) (by rcases ha with rfl|rfl|rfl <;> decide) hR (2*n) j
  simpa only [twoLogPolynomial, show 6*(2*n)=12*n by omega] using h

end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman
noncomputable section
open MeasureTheory Set
open scoped Interval

/-- A Laurent kernel common to the two adjacent logarithmic intervals. -/
def twoLogKernel (x : ℝ) : ℝ := (x-6)^6*(x-8)^4*(x-9)^3*(x-7)/x^6

def twoLogMomentIntegrand (n : ℕ) (x : ℝ) : ℝ := twoLogKernel x^(2*n)*(x-8)/x

def twoLogMomentLeft (n : ℕ) : ℝ := ∫ x in (6:ℝ)..8, twoLogMomentIntegrand n x

def twoLogMomentRight (n : ℕ) : ℝ := ∫ x in (8:ℝ)..9, twoLogMomentIntegrand n x

private def gridBound (i : ℕ) : Prop :=
  let z : ℤ := i
  10*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
    (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6

private instance (i : ℕ) : Decidable (gridBound i) := by unfold gridBound; infer_instance

private theorem gridBound_cert (i : ℕ) (hi : i ≤ 3000) : gridBound i := by
  have cert : (List.range 3001).all (fun j => decide (gridBound j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr (by omega)))

/-- A rational interval certificate bounds the kernel on all of `[6,9]`. -/
theorem twoLogKernel_abs_le {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogKernel x| ≤ (9/10)/4^8 := by
  let i : ℕ := ⌊1000*(x-6)⌋₊
  have hlo : (i:ℝ) ≤ 1000*(x-6) := Nat.floor_le (by linarith)
  have hhi : 1000*(x-6) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hmax : i ≤ 3000 := by exact_mod_cast (show (i:ℝ) ≤ 3000 by linarith)
  have hb := gridBound_cert i hmax
  dsimp only [gridBound] at hb
  let z : ℝ := i
  have hcert : (10:ℝ)*4^8*(z+1)^6*(max (2000-z) (z+1-2000))^4*(3000-z)^3*
      (max (1000-z) (z+1-1000)) ≤ 9*1000^8*(6000+z)^6 := by
    dsimp only [z]
    exact_mod_cast hb
  change z ≤ _ at hlo
  change _ < z+1 at hhi
  have h8' : 1000*|x-8| ≤ max (2000-z) (z+1-2000) := by
    rw [show (1000:ℝ)*|x-8| = |1000*(x-8)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (2000-z) (z+1-2000), le_max_right (2000-z) (z+1-2000)]
  have h7' : 1000*|x-7| ≤ max (1000-z) (z+1-1000) := by
    rw [show (1000:ℝ)*|x-7| = |1000*(x-7)| by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1000)] ]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (1000-z) (z+1-1000), le_max_right (1000-z) (z+1-1000)]
  have h6' : 1000*|x-6| ≤ z+1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h9' : 1000*|x-9| ≤ 3000-z := by rw [abs_of_nonpos (by linarith)]; linarith
  have hx' : 6000+z ≤ 1000*x := by linarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : 0 ≤ 3000-z := by linarith
  have H : 10*4^8*(1000*|x-6|)^6*(1000*|x-8|)^4*(1000*|x-9|)^3*(1000*|x-7|) ≤
      9*1000^8*(1000*x)^6 := by
    refine le_trans ?_ (hcert.trans ?_)
    · gcongr
    · gcongr
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ x by linarith)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [H]

end
end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman

open Polynomial MeasureTheory
open scoped Interval

private theorem twoLog_integrand_eq (n : ℕ) (x : ℝ) :
    aeval x (twoLogPolynomial n) / x^(12*n+1) = twoLogMomentIntegrand n x := by
  simp only [twoLogPolynomial, twoLogNumerator, map_pow, map_mul, map_sub, aeval_X, aeval_C,
    twoLogMomentIntegrand, twoLogKernel]
  simp only [map_ofNat]
  rw [div_pow, ← pow_mul, show 6*(2*n) = 12*n by omega, pow_succ x (12*n)]
  rw [div_mul_eq_mul_div, div_div]

private theorem twoLog_interval_integer (n : ℕ) {a b : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (ha' : a = 6 ∨ a = 8 ∨ a = 9) (hb' : b = 6 ∨ b = 8 ∨ b = 9) :
    ∃ A : ℤ, (twoLogCoeff n : ℝ) * Real.log ((b : ℝ)/a) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
  obtain ⟨z, hz⟩ := laurent_integral_cleared (twoLogPolynomial n)
    (by omega : 12*n ≤ 16*n+1) (twoLogPolynomial_degree n) ha (ha.trans_le hab)
    (twoLog_endpoint ha' n) (twoLog_endpoint hb' n)
  have hi : (∫ x in (a : ℝ)..b, aeval x (twoLogPolynomial n) / x^(12*n+1)) =
      ∫ x in (a : ℝ)..b, twoLogMomentIntegrand n x := by
    apply intervalIntegral.integral_congr
    exact fun x _ => twoLog_integrand_eq n x
  rw [hi] at hz
  refine ⟨-z, ?_⟩
  simpa only [twoLogCoeff, Int.cast_mul, Int.cast_natCast, Int.cast_neg, sub_neg_eq_add] using hz.symm

/-- The adjacent intervals give simultaneous rational approximants with exactly
the same logarithmic coefficient at each index. -/
theorem twoLog_approximants (n : ℕ) : ∃ A B : ℤ,
    (twoLogCoeff n : ℝ) * Real.log (8/6) - A =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentLeft n ∧
    (twoLogCoeff n : ℝ) * Real.log (9/8) - B =
      (Nat.lcmUpto (16*n+1) : ℝ) * twoLogMomentRight n := by
  obtain ⟨A, hA⟩ := twoLog_interval_integer n (a:=6) (b:=8) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨B, hB⟩ := twoLog_interval_integer n (a:=8) (b:=9) (by decide) (by decide) (by decide) (by decide)
  exact ⟨A, B, by simpa only [twoLogMomentLeft, Int.cast_ofNat] using hA,
    by simpa only [twoLogMomentRight, Int.cast_ofNat] using hB⟩

end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman
noncomputable section
open MeasureTheory Set
open scoped Interval

private theorem twoLogMomentIntegrable (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (twoLogMomentIntegrand n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hp : Continuous (fun x : ℝ => (x-6)^6*(x-8)^4*(x-9)^3*(x-7)) := by fun_prop
  have hc : ContinuousOn twoLogKernel (Icc a b) :=
    hp.continuousOn.div (continuousOn_id.pow 6) (fun x hx => pow_ne_zero _ (hn x hx))
  exact ((hc.pow _).mul (continuousOn_id.sub continuousOn_const)).div continuousOn_id hn

private theorem twoLogMomentIntegrand_right_nonneg (n : ℕ) {x : ℝ} (hx : 8 ≤ x) :
    0 ≤ twoLogMomentIntegrand n x := by
  unfold twoLogMomentIntegrand
  rw [pow_mul]
  exact div_nonneg (mul_nonneg (pow_nonneg (sq_nonneg _) _) (by linarith)) (by linarith)

theorem twoLogMoment_signs (n : ℕ) :
    twoLogMomentLeft n ≤ 0 ∧ 0 ≤ twoLogMomentRight n := by
  constructor
  · unfold twoLogMomentLeft
    have h := intervalIntegral.integral_nonneg (f := fun x => -twoLogMomentIntegrand n x)
      (by norm_num : (6:ℝ) ≤ 8) (μ:=volume) (by
        intro x hx
        apply neg_nonneg.mpr
        unfold twoLogMomentIntegrand
        rw [pow_mul]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg (sq_nonneg _) _) (sub_nonpos.mpr hx.2)) (by linarith [hx.1]))
    simpa using h
  · exact intervalIntegral.integral_nonneg (by norm_num) fun _ hx =>
      twoLogMomentIntegrand_right_nonneg n hx.1

private theorem twoLogMomentIntegrand_abs_le (n : ℕ) {x : ℝ} (h6 : 6 ≤ x) (h9 : x ≤ 9) :
    |twoLogMomentIntegrand n x| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  have hpos : 0 < x := by linarith
  have hgap : |x-8| ≤ x := by rw [abs_le]; constructor <;> linarith
  simp only [twoLogMomentIntegrand, abs_div, abs_mul, abs_pow, abs_of_pos hpos]
  rw [div_le_iff₀ hpos]
  gcongr
  exact twoLogKernel_abs_le h6 h9

theorem twoLogMoment_abs_le (n : ℕ) :
    |twoLogMomentLeft n| ≤ 2*(((9/10)/4^8:ℝ)^(2*n)) ∧
    |twoLogMomentRight n| ≤ ((9/10)/4^8:ℝ)^(2*n) := by
  constructor
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (6:ℝ)) (b := 8) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n hx.1.le (by linarith [hx.2]))
    rw [show |(8:ℝ)-6| = 2 by norm_num] at h
    simpa [twoLogMomentLeft, Real.norm_eq_abs, mul_comm] using h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (8:ℝ)) (b := 9) (f := twoLogMomentIntegrand n) (by
        intro x hx
        rw [uIoc_of_le (by norm_num)] at hx
        exact twoLogMomentIntegrand_abs_le n (by linarith [hx.1]) hx.2)
    rw [show |(9:ℝ)-8| = 1 by norm_num, mul_one] at h
    exact h

private theorem twoLogKernel_abs_lower_right {x : ℝ} (hx : x ∈ Icc (33/4:ℝ) (17/2)) :
    (1/20000000:ℝ) ≤ |twoLogKernel x| := by
  have h₁ : 2 ≤ |x-6| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₂ : 1/4 ≤ |x-8| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₃ : 1/2 ≤ |x-9| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
  have h₄ : 1 ≤ |x-7| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  have h₅ : |x| ≤ 9 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  simp only [twoLogKernel, abs_div, abs_mul, abs_pow]
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr (by linarith [hx.1])) _)]
  calc
    _ ≤ (1/20000000:ℝ)*9^6 := by gcongr
    _ ≤ 2^6*(1/4:ℝ)^4*(1/2)^3*1 := by norm_num
    _ ≤ _ := by gcongr

/-- Positive geometric lower bound from the quarter interval `[33/4,17/2]`. -/
theorem twoLogMomentRight_lower (n : ℕ) :
    (1/144:ℝ)*(1/20000000:ℝ)^(2*n) ≤ twoLogMomentRight n := by
  let g : ℝ := (1/20000000:ℝ)^(2*n)
  calc
    _ = ∫ _x in (33/4:ℝ)..17/2, g/36 := by simp [g]; ring
    _ ≤ ∫ x in (33/4:ℝ)..17/2, twoLogMomentIntegrand n x := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (twoLogMomentIntegrable n (by norm_num) (by norm_num))
      intro x hx
      have h := pow_le_pow_left₀ (by norm_num) (twoLogKernel_abs_lower_right hx) (2*n)
      rw [← abs_pow, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)] at h
      have hx' : (1/36:ℝ) ≤ (x-8)/x := by
        rw [le_div_iff₀ (by linarith [hx.1])]
        linarith [hx.1]
      calc
        _ = g*(1/36) := by ring
        _ ≤ twoLogKernel x^(2*n)*((x-8)/x) := mul_le_mul h hx' (by norm_num) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        _ = _ := by unfold twoLogMomentIntegrand; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using
          twoLogMomentIntegrand_right_nonneg n hx.1.le
      · exact twoLogMomentIntegrable n (by norm_num) (by norm_num)

/-- The common denominator costs one additional factor of four. -/
theorem twoLogMoment_scaled_upper (n : ℕ) :
    (Nat.lcmUpto (16*n+1):ℝ)*|twoLogMomentLeft n| ≤ 8*(81/100:ℝ)^n ∧
    (Nat.lcmUpto (16*n+1):ℝ)*|twoLogMomentRight n| ≤ 4*(81/100:ℝ)^n := by
  have hd : (Nat.lcmUpto (16*n+1):ℝ) ≤ (4:ℝ)^(16*n+1) := by
    exact_mod_cast lcmUpto_le_four_pow (16*n+1)
  have hid : (4:ℝ)^(16*n+1)*(((9/10)/4^8:ℝ)^(2*n)) = 4*(81/100:ℝ)^n := by
    rw [pow_succ', pow_mul, pow_mul]
    rw [mul_assoc, ← mul_pow]
    norm_num
  obtain ⟨hl,hr⟩ := twoLogMoment_abs_le n
  constructor
  · calc
      _ ≤ (4:ℝ)^(16*n+1)*(2*(((9/10)/4^8:ℝ)^(2*n))) := by gcongr
      _ = 2*((4:ℝ)^(16*n+1)*(((9/10)/4^8:ℝ)^(2*n))) := by ring
      _ = _ := by rw [hid]; ring
  · exact (mul_le_mul hd hr (abs_nonneg _) (by positivity)).trans_eq hid

end
end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman

/-- Transfer a bound on the two adjacent log ratios to the `log 2, log 3`
basis. Slopes outside the wedge (3/2, 2) have a uniform elementary gap. -/
theorem two_log_power_transfer {F : ℕ → ℝ}
    (small : ∀ K, 0 < K → F K ≤ 1/100)
    (near : ∀ m n K : ℕ, 1 ≤ m → 1 ≤ n → m ≤ 2*K → n ≤ 2*K →
      F K ≤ |m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8)|)
    (S K : ℕ) (hK : 0 < K) :
    F K ≤ |(S:ℝ) * Real.log 2 - K * Real.log 3| := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hlo : 2*S ≤ 3*K
  · have hsl : 2*(S:ℝ) ≤ 3*K := by exact_mod_cast hlo
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ Real.log 3 - (3/2)*Real.log 2 by
        linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ -((S:ℝ)*Real.log 2 - K*Real.log 3) := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (neg_le_abs _))
  by_cases hhi : 2*K ≤ S
  · have hsl : 2*(K:ℝ) ≤ S := by exact_mod_cast hhi
    have ha := mul_le_mul_of_nonneg_right hsl htwo
    have hb := mul_le_mul_of_nonneg_left
      (show (1/100:ℝ) ≤ 2*Real.log 2 - Real.log 3 by
        linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]) (Nat.cast_nonneg (α:=ℝ) K)
    have hx : 1/100 ≤ (S:ℝ)*Real.log 2 - K*Real.log 3 := by
      linarith only [ha,hb,hK']
    exact (small K hK).trans (hx.trans (le_abs_self _))
  let m := 2*S-3*K
  let n := 2*K-S
  have hm : (m:ℝ) = 2*(S:ℝ)-3*K := by dsimp [m]; push_cast [Nat.cast_sub (by omega : 3*K ≤ 2*S)]; ring
  have hn : (n:ℝ) = 2*(K:ℝ)-S := by dsimp [n]; push_cast [Nat.cast_sub (by omega : S ≤ 2*K)]; ring
  have hx : Real.log ((8:ℝ)/6) = 2 * Real.log 2 - Real.log 3 := by
    rw [show (8:ℝ)/6 = 2^2/3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hy : Real.log ((9:ℝ)/8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9:ℝ)/8 = 3^2/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have he : m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8) =
      (S:ℝ)*Real.log 2 - K*Real.log 3 := by rw [hm,hn,hx,hy]; ring
  rw [← he]
  exact near m n K (by dsimp [m]; omega) (by dsimp [n]; omega)
    (by dsimp [m]; omega) (by dsimp [n]; omega)

/-- Extend a denominator-only bound to integral numerators. A negative
numerator gives a logarithmic gap of at least `log 3`. -/
theorem two_log_integer_extension {F : ℕ → ℝ} (small : ∀ K, 0 < K → F K ≤ 1/100)
    (bound : ∀ S K : ℕ, 0 < K → F K ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3|)
    (S K : ℤ) (hk : 0 < K) : F K.toNat ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  lift K to ℕ using hk.le
  have hK : 0 < K := by exact_mod_cast hk
  simp only [Int.toNat_natCast, Int.cast_natCast]
  by_cases hs : 0 ≤ S
  · lift S to ℕ using hs
    simpa only [Int.cast_natCast] using bound S K hK
  · have hs' : (S:ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hs)
    have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hlog : 1/100 ≤ (K:ℝ)*Real.log 3 :=
      (show (1/100:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
        (le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) hK')
    have hneg := mul_nonpos_of_nonpos_of_nonneg hs' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact (small K hK).trans ((show 1/100 ≤ -((S:ℝ)*Real.log 2-K*Real.log 3) by linarith only
      [hlog,hneg]).trans (neg_le_abs _))

end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman
/-- Round the real exponent and prefactor from the signed-moment criterion
outwards to integer powers. -/
private theorem round_twoLog_measure {K : ℕ} (hk : 0 < K) :
    let B : ℝ := (10:ℝ)^38 * 10^15
    let μ := Real.log B / Real.log (100/81)
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤
      min (1/2) (1/1000) / (40 * B * (max 1 (8*(8:ℝ)))^μ) * (K:ℝ)^(-μ) := by
  let B : ℝ := 10^38 * 10^15
  let μ := Real.log B / Real.log (100/81)
  change _ ≤ min (1/2) (1/1000) / (40 * B * (max 1 (8*(8:ℝ)))^μ) * (K:ℝ)^(-μ)
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hB : B = (10:ℝ)^53 := by norm_num [B]
  have hρ : (1:ℝ) < 100/81 := by norm_num
  have hμ : μ ≤ 600 := by
    rw [show μ = _ from rfl, div_le_iff₀ (Real.log_pos hρ)]
    have hpow : B ≤ (100/81 : ℝ)^600 := calc
      B = 10^53 := hB
      _ ≤ ((100/81 : ℝ)^11)^53 := by gcongr; norm_num
      _ = (100/81 : ℝ)^(11*53) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hρ.le (by decide)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < B) hpow
  have h64 : (64:ℝ)^μ ≤ (10^2 : ℝ)^600 := calc
    _ ≤ (64:ℝ)^(600:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hμ
    _ = (64:ℝ)^600 := Real.rpow_natCast _ _
    _ ≤ _ := by gcongr; norm_num
  have hK : (K:ℝ)^μ ≤ (K:ℝ)^600 := by
    rw [← Real.rpow_natCast (K:ℝ) 600]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hμ
  have hC : 1000 * (40 * B * (64:ℝ)^μ) ≤ (10:ℝ)^1300 := calc
    _ ≤ (10:ℝ)^3 * (10^2 * 10^53 * (10^2)^600) := by
      rw [hB]
      gcongr <;> norm_num
    _ = (10:ℝ)^1258 := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  rw [show min (1/2 : ℝ) (1/1000) = 1/1000 by norm_num,
    show max 1 (8*(8:ℝ)) = 64 by norm_num, Real.rpow_neg (Nat.cast_nonneg K),
    div_div, one_div, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul hC hK (Real.rpow_nonneg (Nat.cast_nonneg K) _) (by positivity)

end Collatz.ThirdParty.EvanOman

namespace Collatz.ThirdParty.EvanOman

/-- A uniform effective power floor for the homogeneous form. -/
noncomputable def twoLogPowerFloor (K : ℕ) : ℝ := 1 / ((10:ℝ)^1300 * (K:ℝ)^600)

private theorem twoLogPowerFloor_small (K : ℕ) (hk : 0 < K) : twoLogPowerFloor K ≤ 1/100 := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  apply one_div_le_one_div_of_le (by norm_num)
  have hten : (100:ℝ) ≤ 10^1300 :=
    (by norm_num : (100:ℝ) ≤ 10^2).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  exact hten.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK))

/-- The signed moments on the adjacent intervals give a uniform power bound
for all positive weights of height at most twice K. -/
theorem adjacent_log_power_bound (m n K : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmK : m ≤ 2*K) (hnK : n ≤ 2*K) :
    twoLogPowerFloor K ≤ |m * Real.log ((8:ℝ)/6) - n * Real.log ((9:ℝ)/8)| := by
  choose A B hA hB using twoLog_approximants
  let d (i : ℕ) : ℝ := Nat.lcmUpto (16*i+1)
  have hd (i) : (1 : ℝ) ≤ d i := by
    dsimp [d]
    exact_mod_cast (Nat.lcmUpto_pos (16*i+1) : 1 ≤ Nat.lcmUpto (16*i+1))
  apply (round_twoLog_measure (K := K) (by omega)).trans
  apply effective_two_log_of_simultaneous (q := twoLogCoeff) (a := A) (b := B)
    (c := 1/1000) (D := 40) (E := 8) (ρ := 100/81) (Q := 10^38) (T := 10^15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ hm hn hmK hnK
  · intro i
    exact (twoLogCoeff_bound i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by norm_num : (4:ℝ)^16 * 10^28 ≤ 10^38) i) (by norm_num))
  · intro i
    rw [hA i, hB i, abs_mul, abs_mul, Nat.abs_cast]
    obtain ⟨hu, hv⟩ := twoLogMoment_scaled_upper i
    rw [show 8/(100/81 : ℝ)^i = 8*(81/100:ℝ)^i by
      rw [div_eq_mul_inv, ← inv_pow]; norm_num]
    exact max_le hu (hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  · intro i
    rw [hA i, hB i]
    obtain ⟨hl, hr⟩ := twoLogMoment_signs i
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)
      (mul_nonneg (by positivity) hr)
  · intro i
    rw [hB i, abs_of_nonneg (mul_nonneg (by positivity) (twoLogMoment_signs i).2)]
    apply le_trans _ (le_max_right _ _)
    change _ ≤ d i * twoLogMomentRight i
    apply le_trans _ (le_mul_of_one_le_left (twoLogMoment_signs i).2 (hd i))
    apply le_trans _ (twoLogMomentRight_lower i)
    rw [pow_mul, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) i)
      (by positivity) (by norm_num)

/-- An unconditional polynomial lower bound, uniform in the numerator and
with explicit constants, for every positive denominator. -/
theorem two_log_power_bound (S K : ℕ) (hK : 0 < K) :
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| :=
  two_log_power_transfer (F := twoLogPowerFloor) twoLogPowerFloor_small adjacent_log_power_bound S K hK

theorem two_log_power_bound_int (S K : ℤ) (hK : 0 < K) :
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤ |(S:ℝ)*Real.log 2 - K*Real.log 3| := by
  lift K to ℕ using hK.le
  have h := two_log_integer_extension (F := twoLogPowerFloor) twoLogPowerFloor_small two_log_power_bound S K hK
  simpa only [twoLogPowerFloor, Int.toNat_natCast, Int.cast_natCast] using h

