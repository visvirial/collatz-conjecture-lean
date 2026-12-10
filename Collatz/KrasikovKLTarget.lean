import Collatz.KrasikovKL

/-!
# Krasikov–Lagarias bounds for an arbitrary target `t` with `3 ∤ t`

`Collatz/KrasikovKL.lean` proves `kl_main_bound` for every node `a ≡ 2 (mod 3)` that is not
periodic. Here it is applied to a node of the form `a = 2^s t` above an arbitrary target `t > 0`
with `3 ∤ t`, which gives (Krasikov–Lagarias 2003; Mazur 2026 states it for every such `t`)

  `κ N^(u/v) ≤ #{n ≤ N | ∃ k, step^[k] n = t}` for all `N ≥ N0`

with `κ > 0` and `N0` depending on `t` (`card_reaches_ge_kl`), and the same bound for the
accelerated map `kstepT` (`n ↦ n/2`, `n ↦ (3n + 1)/2`, the map `T` of Krasikov–Lagarias and
Mazur; `card_reachesT_ge_kl`). The node `a = 2^s t` is chosen with three properties.

* **Not periodic.** If `t` is not periodic, no `2^m t` is (a predecessor of a non-periodic point
  is not periodic). If `t` is periodic (the trivial cycle `{1, 2, 4}`, or any cycle that might
  exist), its orbit is finite, bounded by some `B`; a periodic point `x` with
  `step^[m] x = t` lies on the cycle of `t`, so `2^B t > B` is not periodic
  (`exists_notPer_two_pow`). No cycle has to be excluded: the induction runs on the
  non-periodic node `a`, whose predecessor sets strictly shrink, and only the subset
  `pred(a) ⊆ pred(t)` is used.
* **`a ≡ 2 (mod 3)`**, by one more doubling if needed (`3 ∤ t`).
* **Positive weight.** The weights `W` are only known to be positive at the class of `5`
  (`h5`, as in `card_reachesOne_ge_kl`). Since `4` has order `3^n` modulo `3^(n+1)`
  (`ZMod.orderOf_one_add_prime`), the powers `4^j` run through all classes `≡ 1 (mod 3)`, so
  some `4^j 2^m t` is `≡ 5` modulo `9 M2 = 3^(m'+2)` and has the weight of `5`
  (`exists_four_pow_mul_modEq`; this needs `M2` to be a power of `3`).

Each `n` whose `step`-orbit hits `a ≡ 2 (mod 3)` also has a `kstepT`-orbit hitting `a` (the
`kstepT` orbit skips only values `3n + 1 ≡ 1 (mod 3)`), and `kstepT^[s] (2^s t) = t`.
-/

namespace Collatz.KL

open Finset

/-! ## Powers of `4` modulo `3^(n+1)` -/

/-- Every class `≡ 1 (mod 3)` modulo `3^(n+1)` is a power of `4`. -/
lemma exists_four_pow_modEq (n y : ℕ) (hy : y % 3 = 1) : ∃ j, 4 ^ j ≡ y [MOD 3 ^ (n + 1)] := by
  set M := 3 ^ (n + 1) with hM
  have hord : orderOf (4 : ZMod M) = 3 ^ n := by
    have := ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) n
    norm_num at this
    exact this
  have hMn : M = 3 * 3 ^ n := by rw [hM, pow_succ, mul_comm]
  have hpos : 0 < 3 ^ n := by positivity
  set P := (range (3 ^ n)).image (fun j => 4 ^ j % M) with hP
  set T := (range (3 ^ n)).image (fun i => 3 * i + 1) with hT
  have hPT : P ⊆ T := by
    intro r hr
    obtain ⟨j, -, rfl⟩ := mem_image.1 hr
    have h3 : 4 ^ j % M % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by rw [hMn]; exact Dvd.intro _ rfl), Nat.pow_mod]
      norm_num
    have hlt : 4 ^ j % M < M := Nat.mod_lt _ (by positivity)
    refine mem_image.2 ⟨4 ^ j % M / 3, mem_range.2 (by omega), by omega⟩
  have hcP : P.card = 3 ^ n := by
    rw [hP, card_image_of_injOn, card_range]
    intro j1 hj1 j2 hj2 h
    have h' : ((4 ^ j1 : ℕ) : ZMod M) = ((4 ^ j2 : ℕ) : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
    push_cast at h'
    exact pow_injOn_Iio_orderOf (x := (4 : ZMod M))
      (by rw [hord]; exact mem_range.1 hj1) (by rw [hord]; exact mem_range.1 hj2) h'
  have hcT : T.card = 3 ^ n := by
    rw [hT, card_image_of_injective _ (fun a b (h : 3 * a + 1 = 3 * b + 1) => by omega), card_range]
  have hPeq : P = T := eq_of_subset_of_card_le hPT (by rw [hcP, hcT])
  have hyT : y % M ∈ T := by
    have h3 : y % M % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by rw [hMn]; exact Dvd.intro _ rfl), hy]
    have hlt : y % M < M := Nat.mod_lt _ (by positivity)
    exact mem_image.2 ⟨y % M / 3, mem_range.2 (by omega), by omega⟩
  rw [← hPeq] at hyT
  obtain ⟨j, -, hj⟩ := mem_image.1 hyT
  exact ⟨j, hj⟩

/-- For `b ≡ c ≡ 2 (mod 3)` some `4^j b` is `≡ c` modulo `3^(n+1)`. -/
lemma exists_four_pow_mul_modEq (n b c : ℕ) (hb : b % 3 = 2) (hc : c % 3 = 2) :
    ∃ j, 4 ^ j * b ≡ c [MOD 3 ^ (n + 1)] := by
  have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, 2 * 3 ^ n - 1 = 2 * k + 1 := ⟨3 ^ n - 1, by omega⟩
  have hy : c * b ^ (2 * 3 ^ n - 1) % 3 = 1 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.mul_mod (_ ^ k), Nat.pow_mod, Nat.pow_mod b, hb, hc]
    norm_num
  obtain ⟨j, hj⟩ := exists_four_pow_modEq n _ hy
  refine ⟨j, ?_⟩
  have hcop : b.Coprime (3 ^ (n + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have he := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow_succ Nat.prime_three] at he
  calc 4 ^ j * b ≡ c * b ^ (2 * 3 ^ n - 1) * b [MOD 3 ^ (n + 1)] := hj.mul_right _
    _ = c * b ^ (3 ^ n * (3 - 1)) := by
        rw [mul_assoc, ← pow_succ, show 2 * 3 ^ n - 1 + 1 = 3 ^ n * (3 - 1) by omega]
    _ ≡ c * 1 [MOD 3 ^ (n + 1)] := he.mul_left _
    _ = c := mul_one c

/-! ## A non-periodic node `2^m t` -/

lemma two_pow_succ_mul (m t : ℕ) : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring

lemma step_two_pow_mul (m t : ℕ) : step^[m] (2 ^ m * t) = t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, two_pow_succ_mul, step_even (by omega),
      show 2 * (2 ^ m * t) / 2 = 2 ^ m * t by omega, ih]

/-- Above every `t > 0` some `2^m t` is not periodic, whether or not `t` lies on a cycle. -/
lemma exists_notPer_two_pow {t : ℕ} (ht : 0 < t) : ∃ m, NotPer step (2 ^ m * t) := by
  by_cases h : NotPer step t
  · exact ⟨0, by simpa using h⟩
  · simp only [NotPer, not_forall, not_not] at h
    obtain ⟨p, hp, hpt⟩ := h
    set B := (range p).sup (fun i => step^[i] t) with hB
    have hle : ∀ i, step^[i] t ≤ B := fun i => by
      rw [← (show Function.IsPeriodicPt step p t from hpt).iterate_mod_apply i]
      exact le_sup (f := fun i => step^[i] t) (mem_range.2 (Nat.mod_lt _ hp))
    refine ⟨B, fun q hq hx => ?_⟩
    have hlt : B < 2 ^ B * t :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ ht)
    have h2 : step^[q * B] (2 ^ B * t) = 2 ^ B * t :=
      (show Function.IsPeriodicPt step q (2 ^ B * t) from hx).mul_const B
    have hqB : q * B = (q * B - B) + B := by
      have : B ≤ q * B := Nat.le_mul_of_pos_left B hq
      omega
    rw [hqB, Function.iterate_add_apply, step_two_pow_mul] at h2
    have := hle (q * B - B)
    omega

/-- The node: `a = 2^s t`, `a ≡ 2 (mod 3)`, not periodic, with the weight of `5`. -/
lemma exists_kl_node {m t : ℕ} (ht : 0 < t) (h3 : t % 3 ≠ 0) :
    ∃ s, (2 ^ s * t) % 3 = 2 ∧ NotPer step (2 ^ s * t) ∧
      (2 ^ s * t) % (3 * (3 * 3 ^ m)) = 5 % (3 * (3 * 3 ^ m)) := by
  obtain ⟨m0, hm0⟩ := exists_notPer_two_pow ht
  -- one more doubling if needed
  obtain ⟨e, he3, heNP⟩ : ∃ e, (2 ^ e * t) % 3 = 2 ∧ NotPer step (2 ^ e * t) := by
    have hnd : (2 ^ m0 * t) % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ 2 ^ m0 * t := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
        omega
      · omega
    rcases (by omega : (2 ^ m0 * t) % 3 = 1 ∨ (2 ^ m0 * t) % 3 = 2) with h1 | h2
    · refine ⟨m0 + 1, ?_, ?_⟩
      · rw [two_pow_succ_mul]; omega
      · refine notPer_of_iterate 1 ?_ hm0
        rw [Function.iterate_one, two_pow_succ_mul, step_even (by omega)]
        omega
    · exact ⟨m0, h2, hm0⟩
  obtain ⟨j, hj⟩ := exists_four_pow_mul_modEq (m + 1) (2 ^ e * t) 5 he3 (by norm_num)
  refine ⟨2 * j + e, ?_, ?_, ?_⟩
  · rw [pow_add, pow_mul, mul_assoc, Nat.mul_mod, Nat.pow_mod]
    norm_num [he3]
  · refine notPer_of_iterate (2 * j) ?_ heNP
    rw [pow_add, mul_assoc, step_two_pow_mul]
  · rw [pow_add, pow_mul, mul_assoc, show 3 * (3 * 3 ^ m) = 3 ^ (m + 1 + 1) by ring]
    norm_num at hj ⊢
    exact hj

/-! ## The bounds -/

section Bounds

variable {W : ℕ → ℕ} {M2 A B1 B3 Q u v : ℕ}

/-- The predecessor set of the node `2^s t` has at least `κ N^(u/v)` elements. -/
theorem exists_node_pre_ge (hM : ∃ m, M2 = 3 ^ m) (hv : 0 < v) (hQ : 0 < Q)
    (hc : KLCert W M2 A B1 B3 Q) (hco : KLCoef A B1 B3 Q u v) (h5 : 0 < W (1 % (3 * M2)))
    {t : ℕ} (ht : 0 < t) (h3 : t % 3 ≠ 0) :
    ∃ s, (2 ^ s * t) % 3 = 2 ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 2 ^ s * t ≤ N →
      κ * (N : ℝ) ^ ((u : ℝ) / v) ≤ ((pre step (2 ^ s * t) N).card : ℝ) := by
  obtain ⟨m, rfl⟩ := hM
  have hM0 : 0 < 3 ^ m := by positivity
  obtain ⟨s, hs3, hsNP, hs5⟩ := exists_kl_node (m := m) ht h3
  set a := 2 ^ s * t with ha
  set ce : ℝ := (u : ℝ) / v with hce_def
  have hwa : wt W (3 ^ m) a = W (1 % (3 * 3 ^ m)) := by
    rw [wt, ← Nat.mod_mul_right_div_self, hs5, Nat.mod_mul_right_div_self]
  have h5R : (0 : ℝ) < W (1 % (3 * 3 ^ m)) := by exact_mod_cast h5
  have hK : 0 < klBig W (3 ^ m) u v := by
    unfold klBig
    have : (W (1 % (3 * 3 ^ m)) : ℝ) ≤ ∑ i ∈ range (3 * 3 ^ m), (W i : ℝ) :=
      single_le_sum (f := fun i => (W i : ℝ)) (fun _ _ => by positivity)
        (mem_range.2 (Nat.mod_lt _ (by omega)))
    have : (0 : ℝ) < ∑ i ∈ range (3 * 3 ^ m), (W i : ℝ) := by linarith
    positivity
  have hapos : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hacpos : (0 : ℝ) < (a : ℝ) ^ ce := by positivity
  refine ⟨s, hs3, (W (1 % (3 * 3 ^ m)) : ℝ) / (klBig W (3 ^ m) u v * (a : ℝ) ^ ce),
    by positivity, fun N hN => ?_⟩
  have hmain := kl_main_bound hM0 hv hQ hc hco N _ a rfl hN hs3 hsNP
  rw [hwa] at hmain
  have e : ((N : ℝ) / a) ^ ce = (N : ℝ) ^ ce / (a : ℝ) ^ ce := by
    rw [Real.div_rpow (by positivity) hapos.le]
  rw [e] at hmain
  calc (W (1 % (3 * 3 ^ m)) : ℝ) / (klBig W (3 ^ m) u v * (a : ℝ) ^ ce) * (N : ℝ) ^ ce
      = ((W (1 % (3 * 3 ^ m)) : ℝ) * ((N : ℝ) ^ ce / (a : ℝ) ^ ce)) / klBig W (3 ^ m) u v := by
        field_simp
    _ ≤ (klBig W (3 ^ m) u v * (pre step a N).card) / klBig W (3 ^ m) u v :=
        div_le_div_of_nonneg_right hmain hK.le
    _ = (pre step a N).card := by field_simp

open Classical in
/-- **Krasikov–Lagarias bound for an arbitrary target**: for `t > 0` with `3 ∤ t`, at least
`κ N^(u/v)` integers `n ≤ N` have a `step`-orbit through `t`, for all large `N`. -/
theorem card_reaches_ge_kl (hM : ∃ m, M2 = 3 ^ m) (hv : 0 < v) (hQ : 0 < Q)
    (hc : KLCert W M2 A B1 B3 Q) (hco : KLCoef A B1 B3 Q u v) (h5 : 0 < W (1 % (3 * M2)))
    {t : ℕ} (ht : 0 < t) (h3 : t % 3 ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      κ * (N : ℝ) ^ ((u : ℝ) / v) ≤
        (((range (N + 1)).filter (fun n => ∃ k, step^[k] n = t)).card : ℝ) := by
  obtain ⟨s, -, κ, hκ, h⟩ := exists_node_pre_ge hM hv hQ hc hco h5 ht h3
  refine ⟨κ, hκ, 2 ^ s * t, fun N hN => (h N hN).trans ?_⟩
  have hsub : pre step (2 ^ s * t) N ⊆ (range (N + 1)).filter (fun n => ∃ k, step^[k] n = t) := by
    intro n hn
    obtain ⟨hnN, j, hj⟩ := mem_pre.1 hn
    simp only [mem_filter, mem_range]
    exact ⟨by omega, s + j, by rw [Function.iterate_add_apply, hj, step_two_pow_mul]⟩
  exact_mod_cast card_le_card hsub

/-! ### The accelerated map `kstepT` -/

lemma kstepT_two_pow_mul (m t : ℕ) : kstepT^[m] (2 ^ m * t) = t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,
      show kstepT (2 ^ (m + 1) * t) = 2 ^ m * t by
        rw [two_pow_succ_mul]
        simp only [kstepT, show 2 * (2 ^ m * t) % 2 = 0 by omega, beq_self_eq_true, Bool.cond_true]
        omega,
      ih]

/-- A `step`-orbit through `a ≢ 1 (mod 3)` is also a `kstepT`-orbit through `a`. -/
lemma kstepT_reaches_of_step {a : ℕ} (ha : a % 3 ≠ 1) :
    ∀ k n, step^[k] n = a → ∃ k', kstepT^[k'] n = a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hk
  rcases k with _ | k
  · exact ⟨0, hk⟩
  rw [Function.iterate_succ_apply] at hk
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hT : kstepT n = step n := by
      simp [kstepT, hn, step_even hn]
    obtain ⟨k', hk'⟩ := ih k (by omega) _ hk
    exact ⟨k' + 1, by rw [Function.iterate_succ_apply, hT, hk']⟩
  · rw [step_odd hn] at hk
    rcases k with _ | k
    · simp at hk; omega
    rw [Function.iterate_succ_apply, step_even (by omega)] at hk
    have hT : kstepT n = (3 * n + 1) / 2 := by
      simp [kstepT, hn]
    obtain ⟨k', hk'⟩ := ih k (by omega) _ hk
    exact ⟨k' + 1, by rw [Function.iterate_succ_apply, hT, hk']⟩

open Classical in
/-- The same bound for the accelerated map `kstepT` (the map `T` of Krasikov–Lagarias and
Mazur): for `t > 0` with `3 ∤ t`, at least `κ N^(u/v)` integers `n ≤ N` have a `kstepT`-orbit
through `t`, for all large `N`. -/
theorem card_reachesT_ge_kl (hM : ∃ m, M2 = 3 ^ m) (hv : 0 < v) (hQ : 0 < Q)
    (hc : KLCert W M2 A B1 B3 Q) (hco : KLCoef A B1 B3 Q u v) (h5 : 0 < W (1 % (3 * M2)))
    {t : ℕ} (ht : 0 < t) (h3 : t % 3 ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      κ * (N : ℝ) ^ ((u : ℝ) / v) ≤
        (((range (N + 1)).filter (fun n => ∃ k, kstepT^[k] n = t)).card : ℝ) := by
  obtain ⟨s, hs3, κ, hκ, h⟩ := exists_node_pre_ge hM hv hQ hc hco h5 ht h3
  refine ⟨κ, hκ, 2 ^ s * t, fun N hN => (h N hN).trans ?_⟩
  have hsub : pre step (2 ^ s * t) N ⊆
      (range (N + 1)).filter (fun n => ∃ k, kstepT^[k] n = t) := by
    intro n hn
    obtain ⟨hnN, j, hj⟩ := mem_pre.1 hn
    obtain ⟨j', hj'⟩ := kstepT_reaches_of_step (by omega) j n hj
    simp only [mem_filter, mem_range]
    exact ⟨by omega, s + j', by rw [Function.iterate_add_apply, hj', kstepT_two_pow_mul]⟩
  exact_mod_cast card_le_card hsub

end Bounds

end Collatz.KL
