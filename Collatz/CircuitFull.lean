import Collatz.CircuitTwoAdic
import Collatz.ThirdParty.EvanOman.TwoLogBound

/-!
# Steiner's theorem: the only circuit is `1 → 2 → 1`

Steiner (1978) proved with Baker's theorem that the only circuit (a `T`-cycle made of one run of
odd steps followed by one run of even steps) is the trivial one. We prove it here without
Baker's theorem, from three ingredients:

* **EvanOman's effective irrationality measure** (`Collatz.ThirdParty.EvanOman`, copied from
  https://github.com/EvanOman/collatz-lean under the MIT license): for all `S` and `K > 0`,
  `1 / (10^1300 K^600) ≤ |S log 2 - K log 3|`.
* **The circuit identity** `n (2^K - 3^k) = 3^k - 2^k` (`IsCircuit.identity`, `K = k + l`).
  Hence `0 < K log 2 - k log 3 = log (2^K / 3^k) ≤ (2^K - 3^k) / 3^k < 1 / n`, and with the
  measure, `n < 10^1300 k^600` (`IsCircuit.lt_ten_pow_mul`).
* **The 2-adic bound** `2^k ≤ n + 1` (`IsCircuit.two_pow_le`). For `k ≥ 2^20` it contradicts
  `n < 10^1300 k^600` (`ten_pow_mul_lt_two_pow`); circuits with `k < 2^20 < 10^490` are
  excluded by the Farey argument and the continued-fraction certificates of
  `no_circuit_lt_ten_pow_490`.

(EvanOman's repository also states Steiner's theorem, `steiner_one_circuit_unconditional`, for
its own Collatz map; we only copy the measure and state the theorem for `IsCircuit`.)
-/

namespace Collatz

set_option exponentiation.threshold 700 in
/-- `10^1300 k^600 < 2^k` for `k ≥ 2^20`. -/
theorem ten_pow_mul_lt_two_pow {k : ℕ} (hk : 2 ^ 20 ≤ k) : 10 ^ 1300 * k ^ 600 < 2 ^ k := by
  have hk0 : k ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
  have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  obtain ⟨m, hm⟩ : ∃ m, Nat.log 2 k = 20 + m := by
    refine ⟨Nat.log 2 k - 20, ?_⟩
    by_contra h
    have : 2 ^ (Nat.log 2 k + 1) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [hm] at h1 h2
  have hexp : 4335 + 600 * (20 + m + 1) ≤ 2 ^ (20 + m) := by
    have h := Nat.mul_le_mul_left (2 ^ 20) (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m)))
    rw [pow_add]
    generalize 2 ^ m = t at h
    have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [this] at h ⊢
    linarith
  have hten : 10 ^ 1300 * 2 < 2 ^ 4335 := by decide +kernel
  have hA : 0 < 10 ^ 1300 := by positivity
  have hP : 0 < k ^ 600 := pow_pos (by omega) 600
  calc 10 ^ 1300 * k ^ 600 < 10 ^ 1300 * 2 * k ^ 600 :=
        Nat.mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right hA one_lt_two) hP
    _ ≤ 2 ^ 4335 * 2 ^ ((20 + m + 1) * 600) := by
      rw [pow_mul]
      exact Nat.mul_le_mul hten.le (Nat.pow_le_pow_left h2.le 600)
    _ = 2 ^ (4335 + 600 * (20 + m + 1)) := by rw [← pow_add, mul_comm (20 + m + 1)]
    _ ≤ 2 ^ (2 ^ (20 + m)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1

/-- **Size bound from the effective measure.** A circuit with `k` odd steps starts below
`10^1300 k^600`. -/
theorem IsCircuit.lt_ten_pow_mul {n k l : ℕ} (hc : IsCircuit n k l) :
    n < 10 ^ 1300 * k ^ 600 := by
  have e := hc.identity
  have h3 := hc.three_pow_lt
  have hk := hc.1
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt h3
  have hnD : n * (D + 1) < 3 ^ k := by
    rw [hD] at e
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ, C = 10 ^ 1300 * k ^ 600 := ⟨10 ^ 1300 * k ^ 600, rfl⟩
  rw [← hCdef]
  have hb := ThirdParty.EvanOman.two_log_power_bound (k + l) k (by omega)
  have hCr : (10 : ℝ) ^ 1300 * (k : ℝ) ^ 600 = C := by
    rw [hCdef, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hCr] at hb
  have hC : (0 : ℝ) < C := by
    rw [← hCr]
    positivity
  clear hCr hCdef
  have h2pos : (0 : ℝ) < 2 ^ (k + l) := by positivity
  have h3pos : (0 : ℝ) < 3 ^ k := by positivity
  have hΛ : ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      Real.log ((2 : ℝ) ^ (k + l) / 3 ^ k) := by
    rw [Real.log_div h2pos.ne' h3pos.ne', Real.log_pow, Real.log_pow]
  have hDr : (2 : ℝ) ^ (k + l) = 3 ^ k + D + 1 := by exact_mod_cast hD
  have hge : 1 ≤ (2 : ℝ) ^ (k + l) / 3 ^ k := by
    rw [le_div_iff₀ h3pos, hDr]
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  rw [hΛ, abs_of_nonneg (Real.log_nonneg hge)] at hb
  have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hge)
  have hR : (2 : ℝ) ^ (k + l) / 3 ^ k - 1 = (D + 1) / 3 ^ k := by
    rw [hDr]
    field_simp
    ring
  have key : (3 : ℝ) ^ k ≤ C * (D + 1) := by
    have := hb.trans (hlog.trans hR.le)
    rw [div_le_div_iff₀ hC h3pos] at this
    linarith
  have hnDr : (n : ℝ) * (D + 1) < 3 ^ k := by exact_mod_cast hnD
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have : (n : ℝ) < C := by
    by_contra h
    push Not at h
    nlinarith
  exact_mod_cast this

/-- **Steiner's theorem** (Steiner 1978), without Baker's theorem: the only circuit is
`1 → 2 → 1`. Uses EvanOman's effective irrationality measure for `log 3 / log 2`
(`Collatz.ThirdParty.EvanOman.two_log_power_bound`). -/
theorem no_circuit {n k l : ℕ} (hc : IsCircuit n k l) : n = 1 ∧ k = 1 ∧ l = 1 := by
  rcases Nat.lt_or_ge k (2 ^ 20) with h | h
  · exact no_circuit_lt_ten_pow_490 hc (lt_of_lt_of_le h
      (by decide +kernel))
  · exfalso
    have h1 := hc.lt_ten_pow_mul
    have h2 := hc.two_pow_le
    have h3 := ten_pow_mul_lt_two_pow h
    generalize 10 ^ 1300 * k ^ 600 = C at h1 h3
    generalize 2 ^ k = t at h2 h3
    omega

/-- Every circuit starts at `1`, so it reaches `1`. -/
theorem reachesOne_of_isCircuit {n k l : ℕ} (hc : IsCircuit n k l) : ReachesOne n := by
  rw [(no_circuit hc).1]
  exact reachesOne_one

end Collatz
