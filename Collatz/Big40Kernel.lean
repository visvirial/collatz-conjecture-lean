import Collatz.Big40Defs
import Collatz.Big40Cert
import Collatz.ExtKernel
import Collatz.Terras

/-!
# Soundness of the checkers for the verification up to `2^40`

* `kstep8_eq`: `kstep8 x = kstepT^[8] x` (the packed table is checked by `decide +kernel`);
* `kdesc8_spec`, `sieve8_spec`: as `kdesc_spec_T`, `sieveExt_spec`;
* `descends_of_resExt8`, `kstepT_descends_of_resExt8`: any verified range below `2^k * M0`
  (e.g. `CollatzBig.descends_below` for `n < 2^32`) together with `resExt8 j0 d M0 M1 fuel`
  (`j0 + d = k`) gives descent of every `2 ≤ n < 2^k * M1`; the bounded version keeps an
  explicit step bound `F ≥ max (2k+1) (8 fuel)` for the coefficient stopping time theorem;
* `lower_expC`, `upper_expC`, `odds_card_ge_of_checkC`, `no_descent_contraC`,
  `cst_of_tablesC`: the cycle-exponent argument of `Collatz.CycleBound` and
  `Collatz.CoeffStop` for any rational bounds `lp / lq < log₂ 3 < up / uq`;
* `lower_conv3`, `upper_conv3`, `pow_bound3`: the convergents `16785921 / 10590737` and
  `17087915 / 10781274` (from `Collatz.Big40Cert`).
-/

namespace Collatz

/-! ## Eight steps at once -/

/-- The packed table `tbl8` is correct. -/
theorem kstep8_table : ∀ r, r < 256 →
    ((tbl8 >>> (32 * r)) % 4294967296) >>> 16 = 3 ^ oddCount 8 r ∧
      ((tbl8 >>> (32 * r)) % 4294967296) % 65536 = kstepT^[8] r := by
  decide +kernel

lemma kstep8_def (x : ℕ) : kstep8 x =
    (((tbl8 >>> (32 * (x % 256))) % 4294967296) >>> 16) * (x / 256) +
      ((tbl8 >>> (32 * (x % 256))) % 4294967296) % 65536 := rfl

lemma blt_eq_decide (x y : ℕ) : Nat.blt x y = decide (x < y) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

lemma ble_eq_decide (x y : ℕ) : Nat.ble x y = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem kstep8_eq (x : ℕ) : kstep8 x = kstepT^[8] x := by
  obtain ⟨h1, h2⟩ := kstep8_table (x % 256) (Nat.mod_lt _ (by norm_num))
  have ha := iterate_affine (k := 8) (m := x / 256) (r := x % 256) 8 le_rfl
  have hx : 2 ^ 8 * (x / 256) + x % 256 = x := by
    have := Nat.div_add_mod x 256
    norm_num
    omega
  rw [hx] at ha
  rw [ha, kstep8_def, h1, h2]
  simp

/-- `certAux8` is `certAux`. -/
theorem certAux8_eq (K r : ℕ) : ∀ fuel a b, certAux8 K r fuel a b = certAux K r fuel a b
  | 0, _, _ => rfl
  | f + 1, a, b => by
    have e : certAux8 K r (f + 1) a b = (Nat.beq (a % 2) 0 &&
        cond (Nat.beq (b % 2) 0) (certStep8 K r (certAux8 K r f) (a / 2) (b / 2))
          (certStep8 K r (certAux8 K r f) (3 * a) (3 * b + 1))) := rfl
    rw [e]
    simp only [certAux, next, certStep8, certAux8_eq K r f, blt_eq_decide, ble_eq_decide]
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [ha, hb]

theorem cert8_eq (k r : ℕ) : cert8 k r = cert k r := by
  have e : cert8 k r = certAux8 (2 ^ k) r (2 * k + 1) (2 ^ k) r := rfl
  rw [e, certAux8_eq]
  rfl

/-- `kdesc8` in units of accelerated steps, with the bound. -/
lemma kdesc8_spec {n0 : ℕ} :
    ∀ {fuel x : ℕ}, kdesc8 n0 fuel x = true → ∃ i, 1 ≤ i ∧ i ≤ 8 * fuel ∧ kstepT^[i] x < n0
  | 0, x, h => by
    have : kdesc8 n0 0 x = false := rfl
    simp [this] at h
  | f + 1, x, h => by
    have e : kdesc8 n0 (f + 1) x = ((kstep8 x).blt n0 || kdesc8 n0 f (kstep8 x)) := rfl
    rw [e, Bool.or_eq_true, Nat.blt_eq, kstep8_eq] at h
    rcases h with h | h
    · exact ⟨8, by omega, by omega, h⟩
    · obtain ⟨i, hi, hif, he⟩ := kdesc8_spec h
      exact ⟨i + 8, by omega, by omega, by rw [Function.iterate_add_apply]; exact he⟩

lemma descends_of_kstepT_lt {n i : ℕ} (hi : 1 ≤ i) (h : kstepT^[i] n < n) : Descends n := by
  obtain ⟨j, hj, he⟩ := step_iterate_of_kstepT i n
  exact ⟨j, by omega, he ▸ h⟩

/-! ## The sieve -/

/-- Generic soundness of `sieve8` (as `sieveExt_spec`). -/
theorem sieve8_spec (P : ℕ → Prop) {k M0 M1 fuel : ℕ} (hM0 : 1 ≤ M0)
    (hcert : ∀ j n, j ≤ k → cert j (n % 2 ^ j) = true → 2 ^ j ≤ n → P n)
    (hkd : ∀ n, kdesc8 n fuel n = true → P n) :
    ∀ d j r, j + d ≤ k → sieve8 M0 M1 fuel d j r = true → ∀ n, n % 2 ^ j = r →
      2 ^ (j + d) * M0 ≤ n → n < 2 ^ (j + d) * M1 → P n := by
  intro d
  induction d with
  | zero =>
    intro j r hjk h n hr h0 h1
    have e : sieve8 M0 M1 fuel 0 j r = (cert8 j r ||
        kallFrom (fun m => kdesc8 (2 ^ j * m + r) fuel (2 ^ j * m + r)) M0 (M1 - M0)) := rfl
    rw [e, Bool.or_eq_true, cert8_eq] at h
    rw [Nat.add_zero] at h0 h1
    have hpos : 0 < 2 ^ j := by positivity
    rcases h with hc | hall
    · exact hcert j n (by omega) (hr ▸ hc) (le_trans (Nat.le_mul_of_pos_right _ hM0) h0)
    · have hnm : 2 ^ j * (n / 2 ^ j) + r = n := by rw [← hr]; exact Nat.div_add_mod n (2 ^ j)
      have hm0 : M0 ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact h0)
      have hm1 : n / 2 ^ j < M1 := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [mul_comm]; exact h1)
      have := kallFrom_spec hall (n / 2 ^ j) hm0 (by omega)
      rw [hnm] at this
      exact hkd n this
  | succ d ih =>
    intro j r hjk h n hr h0 h1
    have e : sieve8 M0 M1 fuel (d + 1) j r = (cert8 j r ||
        (sieve8 M0 M1 fuel d (j + 1) r && sieve8 M0 M1 fuel d (j + 1) (r + 2 ^ j))) := rfl
    rw [e, Bool.or_eq_true, Bool.and_eq_true, cert8_eq] at h
    rw [show j + (d + 1) = (j + 1) + d by omega] at h0 h1
    rcases h with hc | ⟨ha, hb⟩
    · have h2 : 2 ^ j ≤ 2 ^ (j + 1 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hcert j n (by omega) (hr ▸ hc)
        (le_trans h2 (le_trans (Nat.le_mul_of_pos_right _ hM0) h0))
    · have hsplit := (Nat.mod_pow_succ (x := n) (b := 2) (k := j))
      rw [hr] at hsplit
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with hp | hp
      · rw [hp, Nat.mul_zero, Nat.add_zero] at hsplit
        exact ih (j + 1) r (by omega) ha n hsplit h0 h1
      · rw [hp, Nat.mul_one] at hsplit
        exact ih (j + 1) (r + 2 ^ j) (by omega) hb n hsplit h0 h1

/-- Combining the existing `resCheck` range with the `resExt` range. -/
theorem of_low_resExt8 (P : ℕ → Prop) {k j0 d M0 M1 fuel : ℕ} (hk : j0 + d = k)
    (hM0 : 1 ≤ M0)
    (hlow : ∀ n, 2 ≤ n → n < 2 ^ k * M0 → P n)
    (hcert : ∀ j n, j ≤ k → cert j (n % 2 ^ j) = true → 2 ^ j ≤ n → P n)
    (hkd : ∀ n, kdesc8 n fuel n = true → P n)
    (h1 : ∀ r < 2 ^ j0, resExt8 j0 d M0 M1 fuel r = true) :
    ∀ n, 2 ≤ n → n < 2 ^ k * M1 → P n := by
  intro n hn2 hn
  rcases Nat.lt_or_ge n (2 ^ k * M0) with hlt | hge
  · exact hlow n hn2 hlt
  · subst hk
    exact sieve8_spec P hM0 hcert hkd d j0 (n % 2 ^ j0) le_rfl
      (h1 _ (Nat.mod_lt _ (by positivity))) n rfl hge hn

/-- **Soundness of `resExt8`**: a verified range below `2^k * M0` and the sieve `resExt8`
give descent of every `2 ≤ n < 2^k * M1`. -/
theorem descends_of_resExt8 {k j0 d M0 M1 fuel : ℕ} (hk : j0 + d = k) (hM0 : 1 ≤ M0)
    (hlow : ∀ n, 2 ≤ n → n < 2 ^ k * M0 → Descends n)
    (h1 : ∀ r < 2 ^ j0, resExt8 j0 d M0 M1 fuel r = true) :
    ∀ n, 2 ≤ n → n < 2 ^ k * M1 → Descends n :=
  of_low_resExt8 Descends hk hM0 hlow (fun _ _ _ hc hn => descends_of_cert hc rfl hn)
    (fun _ h => by
      obtain ⟨i, hi, -, he⟩ := kdesc8_spec h
      exact descends_of_kstepT_lt hi he) h1

/-- Bounded version of `descends_of_resExt8`, in accelerated steps. -/
theorem kstepT_descends_of_resExt8 {k j0 d M0 M1 fuel F : ℕ} (hk : j0 + d = k) (hM0 : 1 ≤ M0)
    (hF1 : 2 * k + 1 ≤ F) (hF2 : 8 * fuel ≤ F)
    (hlow : ∀ n, 2 ≤ n → n < 2 ^ k * M0 → ∃ i, 1 ≤ i ∧ i ≤ F ∧ kstepT^[i] n < n)
    (h1 : ∀ r < 2 ^ j0, resExt8 j0 d M0 M1 fuel r = true) :
    ∀ n, 2 ≤ n → n < 2 ^ k * M1 → ∃ i, 1 ≤ i ∧ i ≤ F ∧ kstepT^[i] n < n := by
  refine of_low_resExt8 _ hk hM0 hlow ?_ ?_ h1
  · intro j n hj hc hn
    have hK : 0 < 2 ^ j := by positivity
    have hpos : 1 ≤ n / 2 ^ j := (Nat.one_le_div_iff hK).2 hn
    obtain ⟨i, a', b', hi, hif, ha', hb', he⟩ := certAux_spec_bounded hc (n / 2 ^ j)
    rw [Nat.div_add_mod n (2 ^ j)] at he
    have hlt : step^[i] n < n := by
      rw [he]
      have : a' * (n / 2 ^ j) < 2 ^ j * (n / 2 ^ j) := Nat.mul_lt_mul_of_pos_right ha' hpos
      have := Nat.div_add_mod n (2 ^ j)
      omega
    obtain ⟨i', hi', hii, hT⟩ := kstepT_lt_of_step_lt hlt
    exact ⟨i', hi', by omega, hT⟩
  · intro n h
    obtain ⟨i, hi, hif, he⟩ := kdesc8_spec h
    exact ⟨i, hi, by omega, he⟩

/-! ## Cycle exponents for any rational bounds on `log₂ 3` -/

/-- `lower_exp` for any bound `lp / lq < log₂ 3`. -/
lemma lower_expC {lp lq a b : ℕ} (hconv : 2 ^ lp < 3 ^ lq) (hlq : 0 < lq) (hb : 1 ≤ b)
    (h : 3 ^ b < 2 ^ a) : lp * b < a * lq := by
  have h1 : 2 ^ (lp * b) < 3 ^ (lq * b) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hconv (by omega)
  have h2 : 3 ^ (lq * b) < 2 ^ (a * lq) := by
    rw [mul_comm lq b, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h (by omega)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans h2)

/-- `upper_exp` for any bound `log₂ 3 < up / uq`. -/
lemma upper_expC {up uq a b N : ℕ} (hconv : 3 ^ uq < 2 ^ up) (huq : 0 < uq) (hb : 1 ≤ b)
    (hN : 1 ≤ N) (h : N ^ b * 2 ^ a ≤ (3 * N + 1) ^ b) :
    a * uq * (3 * N) * KD < b * (up * (3 * N) * KD + KN * uq) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hKNr : (0 : ℝ) < KN := by norm_num [KN]
  have hKDr : (0 : ℝ) < KD := by norm_num [KD]
  have hUQr : (0 : ℝ) < uq := by exact_mod_cast huq
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  -- logarithmic form of the hypothesis
  have hR : (N : ℝ) ^ b * 2 ^ a ≤ (3 * N + 1) ^ b := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  -- log (3N+1) ≤ log 3 + log N + 1/(3N)
  have hD : Real.log (3 * N + 1) ≤ Real.log 3 + Real.log N + 1 / (3 * N) := by
    have e : (3 * N + 1 : ℝ) = (3 * N) * ((3 * N + 1) / (3 * N)) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
      (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := (3 * N + 1) / (3 * N)) (by positivity)
    have e2 : (3 * N + 1 : ℝ) / (3 * N) - 1 = 1 / (3 * N) := by field_simp; ring
    linarith
  -- uq log 3 < up log 2
  have hU : (uq : ℝ) * Real.log 3 < up * Real.log 2 := by
    have h1 : (((3 ^ uq : ℕ)) : ℝ) < (((2 ^ up : ℕ)) : ℝ) := Nat.cast_lt.mpr hconv
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      Nat.cast_ofNat] at h2
    exact h2
  have hL2 : (KD : ℝ) / KN < Real.log 2 := by
    have := Real.log_two_gt_d9
    rw [KD, KN]
    norm_num at this ⊢
    linarith
  have hL2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- a log 2 ≤ b log 3 + b / (3N)
  have hA : (a : ℝ) * Real.log 2 ≤ b * Real.log 3 + b * (1 / (3 * N)) := by
    have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ b)
    nlinarith
  -- multiply by uq * 3N:  X * log 2 < b * uq, where X = a uq 3N - b up 3N
  set X : ℝ := a * uq * (3 * N) - b * up * (3 * N) with hX
  have h3N : (0 : ℝ) < 3 * N := by positivity
  have hXlt : X * Real.log 2 < b * uq := by
    have e1 : (b : ℝ) * (1 / (3 * N)) * (uq * (3 * N)) = b * uq := by field_simp
    have h1 := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ uq * (3 * N))
    have h2 : (b : ℝ) * Real.log 3 * (uq * (3 * N)) < b * up * (3 * N) * Real.log 2 := by
      have := mul_lt_mul_of_pos_left hU (by positivity : (0 : ℝ) < b * (3 * N))
      nlinarith
    rw [hX]
    nlinarith
  -- conclude X * KD < b * KN * uq
  have hgoal : X * KD < b * KN * uq := by
    rcases le_or_gt X 0 with hx | hx
    · have : (0 : ℝ) < b * KN * uq := mul_pos (mul_pos (by linarith) hKNr) hUQr
      nlinarith
    · have hKN : (0 : ℝ) < KN := hKNr
      have : X * (KD / KN) < X * Real.log 2 := mul_lt_mul_of_pos_left hL2 hx
      have e : X * (KD / KN) * KN = X * KD := by field_simp
      nlinarith
  have : ((a * uq * (3 * N) * KD : ℕ) : ℝ) < ((b * (up * (3 * N) * KD + KN * uq) : ℕ) : ℝ) := by
    push_cast
    rw [hX] at hgoal
    ring_nf at hgoal ⊢
    linarith
  exact_mod_cast this

theorem odds_card_ge_of_checkC {lp lq up uq n p N B : ℕ} (hlc : 2 ^ lp < 3 ^ lq) (hlq : 0 < lq)
    (huc : 3 ^ uq < 2 ^ up) (huq : 0 < uq) (hc : IsCycle n p) (hnr : ¬ ReachesOne n)
    (hN : 1 ≤ N) (hsmall : ∀ y, 1 ≤ y → y < N → ReachesOne y)
    (hchk : kall (cycCheckC lp lq up uq N) B = true) : B ≤ (odds n p).card := by
  have hm : ∀ i ∈ odds n p, N ≤ step^[i] n := by
    intro i _
    by_contra hlt
    exact not_reachesOne_iterate hnr i (hsmall _ (iterate_pos hc.1 i) (by omega))
  have hb1 : 1 ≤ (odds n p).card := Finset.card_pos.2 (odds_nonempty hc)
  have hup := upper_expC huc huq hb1 hN (two_pow_le hc hm)
  have hlow := lower_expC hlc hlq hb1 (three_pow_lt_two_pow hc)
  by_contra hb
  have h1 := kall_spec hchk _ (by omega : (odds n p).card < B)
  unfold cycCheckC at h1
  rw [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h1
  rcases h1 with h0 | h1
  · omega
  · set a := (evens n p).card
    set b := (odds n p).card
    have ha : b * lp / lq + 1 ≤ a := by
      have : b * lp / lq < a := (Nat.div_lt_iff_lt_mul hlq).2 (by rw [mul_comm b lp]; exact hlow)
      omega
    have : uq * (3 * N) * KD * (b * lp / lq + 1) ≤ uq * (3 * N) * KD * a :=
      Nat.mul_le_mul_left _ ha
    have e : a * uq * (3 * N) * KD = uq * (3 * N) * KD * a := by ring
    omega

/-- `cycCheckC` rules out the pair `(j, s)`. -/
theorem no_descent_contraC {lp lq up uq N B s j : ℕ} (hlc : 2 ^ lp < 3 ^ lq) (hlq : 0 < lq)
    (huc : 3 ^ uq < 2 ^ up) (huq : 0 < uq) (hN : 1 ≤ N)
    (hchk : kall (cycCheckC lp lq up uq N) B = true)
    (hs : 1 ≤ s) (hsB : s < B) (h3 : 3 ^ s < 2 ^ j) (h : N ^ s * 2 ^ j ≤ (3 * N + 1) ^ s) :
    False := by
  have hup := upper_expC huc huq hs hN h
  have hlow := lower_expC hlc hlq hs h3
  have h1 := kall_spec hchk s hsB
  unfold cycCheckC at h1
  rw [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h1
  rcases h1 with h0 | h1
  · omega
  · have ha : s * lp / lq + 1 ≤ j := by
      have : s * lp / lq < j :=
        (Nat.div_lt_iff_lt_mul hlq).2 (by rw [mul_comm s lp]; exact hlow)
      omega
    have : uq * (3 * N) * KD * (s * lp / lq + 1) ≤ uq * (3 * N) * KD * j :=
      Nat.mul_le_mul_left _ ha
    have e : j * uq * (3 * N) * KD = uq * (3 * N) * KD * j := by ring
    omega

/-- `cst_of_tables` with `cycCheckC` (any bounds on `log₂ 3`) for the range `N1`. -/
theorem cst_of_tablesC {lp lq up uq fuel F N0 N1 B0 B1 : ℕ}
    (hlc : 2 ^ lp < 3 ^ lq) (hlq : 0 < lq) (huc : 3 ^ uq < 2 ^ up) (huq : 0 < uq)
    (hN0 : 1 ≤ N0) (hN1 : 1 ≤ N1)
    (hsmall : ∀ n, 2 ≤ n → n < N0 → cstCheck fuel n = true)
    (hmid : ∀ n, 2 ≤ n → n < N1 → ∃ i, 1 ≤ i ∧ i ≤ F ∧ kstepT^[i] n < n)
    (hc0 : kall (cycCheck2 N0) B0 = true) (hc1 : kall (cycCheckC lp lq up uq N1) B1 = true)
    (hF : ∀ s j, 3 ^ s < 2 ^ j → j < F → s < B0)
    {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (h3 : 3 ^ oddCount j n < 2 ^ j)
    (hB1 : oddCount j n < B1) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ kstepT^[i] n < n := by
  by_contra hno
  push Not at hno
  have hnd : ∀ i, 1 ≤ i → i ≤ j → n ≤ kstepT^[i] n := fun i h1 h2 => hno i h1 h2
  have hineq := pow_two_le_of_no_descent (by omega) hnd
  have hs1 : 1 ≤ oddCount j n := by
    by_contra h0
    push Not at h0
    have : oddCount j n = 0 := by omega
    rw [this, pow_zero, pow_zero, mul_one] at hineq
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  rcases Nat.lt_or_ge n N0 with h0 | h0
  · obtain ⟨j0, hj0, halive, hc, hd⟩ := cstCheck_spec hn (hsmall n hn h0)
    have hj0j : j0 ≤ j := by
      by_contra hgt
      push Not at hgt
      have := halive j hgt
      omega
    exact absurd hd (by have := hnd j0 hj0 hj0j; omega)
  rcases Nat.lt_or_ge n N1 with h1 | h1
  · obtain ⟨i, hi, hiF, hd⟩ := hmid n hn h1
    have hji : j < i := by
      by_contra hle
      push Not at hle
      have := hnd i hi hle
      omega
    exact no_descent_contra hN0 hc0 hs1 (hF _ _ h3 (by omega)) h3 (pow_two_le_mono hN0 h0 hineq)
  · exact no_descent_contraC hlc hlq huc huq hN1 hc1 hs1 hB1 h3 (pow_two_le_mono hN1 h1 hineq)

/-! ## The convergents `16785921 / 10590737 < log₂ 3 < 17087915 / 10781274` -/

theorem lower_conv3 : 2 ^ 16785921 < 3 ^ 10590737 := by
  rw [show 16785921 = 1048576 * 16 + 8705 by norm_num,
    show 10590737 = 1048576 * 10 + 104977 by norm_num]
  exact Big40Cert.lower _ fun _ _ => rfl

theorem upper_conv3 : 3 ^ 10781274 < 2 ^ 17087915 := by
  rw [show 10781274 = 1048576 * 10 + 295514 by norm_num,
    show 17087915 = 1048576 * 16 + 310699 by norm_num]
  exact Big40Cert.upper _ fun _ _ => rfl

theorem pow_bound3 : 2 ^ 17087914 < 3 ^ 10781274 := by
  rw [show 17087914 = 1048576 * 16 + 310698 by norm_num,
    show 10781274 = 1048576 * 10 + 295514 by norm_num]
  exact Big40Cert.powBound _ fun _ _ => rfl

/-- `3^s < 2^j`, `j ≤ J1` and `2^J1 < 3^B` give `s < B`. Stated for variables, so that applying
it to `pow_bound3` never makes the kernel compare two forms of a closed huge power (which it
would try to evaluate). -/
lemma lt_of_three_pow_lt {s j J1 B : ℕ} (hpow : 2 ^ J1 < 3 ^ B) (hj : j ≤ J1)
    (h : 3 ^ s < 2 ^ j) : s < B := by
  have : 3 ^ s < 3 ^ B :=
    lt_of_lt_of_le h (le_trans (Nat.pow_le_pow_right (by norm_num) hj) hpow.le)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this

theorem odds_card_ge_of_check3 {n p N B : ℕ} (hc : IsCycle n p) (hnr : ¬ ReachesOne n)
    (hN : 1 ≤ N) (hsmall : ∀ y, 1 ≤ y → y < N → ReachesOne y)
    (hchk : kall (cycCheck3 N) B = true) : B ≤ (odds n p).card :=
  odds_card_ge_of_checkC lower_conv3 (by norm_num) upper_conv3 (by norm_num) hc hnr hN hsmall hchk

end Collatz
