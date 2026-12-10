import Collatz.MCycle
import Collatz.Cycle

/-!
# `m`-cycles: the 2-adic size of the block starts

`Collatz.MCycle` bounds an `m`-cycle of `T = kstepT` through `N^m 2^K ≤ (N + 1)^m 3^k` when all
its elements are `≥ N`. Only the `m` *block starts* enter that bound: writing `s_j` for the first
(odd) element of the `j`-th odd run and `e_j` for the (even) element following that run, the
identity `2^K ∏ b(xᵢ) = 3^k ∏ a(xᵢ)` reads `2^K / 3^k = ∏_j (1 + 1/s_j) / (1 + 1/e_j)`, so
`2^K S ≤ 3^k P` with `S = ∏ s_j`, `P = ∏ (s_j + 1)` (`start_prod_le`).

The block starts carry 2-adic information. For odd `y`, `2 (T y + 1) = 3 (y + 1)`, so along every
odd step the factor `2` moves from `y + 1` to `T y + 1`; collecting these identities over the cycle
gives `2^k ∏ (e_j + 1) = 3^k ∏ (s_j + 1)`, hence `2^k ∣ P` (`two_pow_dvd_start_prod`). (For a
single block this is `s ≡ -1 (mod 2^k)`, the fact behind `Collatz.CircuitTwoAdic`.)

With `s_j ≥ N` for all `j` and `P ≥ 2^k`, the product `∏ (1 + 1/s_j)` is largest when `m - 1` of
the `s_j` equal `N` and the last one carries the rest of `P`:
`N^(m-1) P ≤ (N + 1)^(m-1) (S + N^(m-1))` (`prod_succ_le_of_card_le`). Hence
`N^(m-1) 2^K (2^k - (N + 1)^(m-1)) ≤ (N + 1)^(m-1) 3^k 2^k` (`mcycle_size_two_adic`): up to a
factor `1 + O((N + 1)^(m-1) / 2^k)`, one block costs nothing, and `m` becomes `m - 1` in the
Farey argument (`mcycle_k_ge_of_farey_two_adic`). The extra hypothesis `k ≥ k₀` (with `2^k₀` a bit
larger than `(N + 1)^(m-1) M`) comes from a weaker cycle bound (`reachesOne_of_mcycle_two_adic`).
Without a verified range (`N = 1`) nothing is gained for `m ≥ 2`: a block of length `1` may start
at a small number.

Applied with the verification of all `n < 1024`: no nontrivial `T`-cycle with at most `2` odd
blocks and fewer than `1636` odd steps, at most `4` and fewer than `306`, at most `6` and fewer
than `253`, at most `8` and fewer than `200` (`Collatz.reachesOne_of_mcycle_two` etc.;
`Collatz.MCycle` gave `306` for `m ≤ 3`).
-/

namespace Collatz

open Finset

/-! ### The block starts bound the cycle -/

lemma start_aT_le_bT (y : ℕ) :
    (if y % 2 = 0 ∧ kstepT y % 2 = 1 then kstepT y else 1) * aT (kstepT y)
      ≤ (if y % 2 = 0 ∧ kstepT y % 2 = 1 then kstepT y + 1 else 1) * bT y := by
  unfold aT bT
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (kstepT y) with h' | h'
  all_goals simp [h, h']
  rw [mul_comm]

/-- `2^K S ≤ 3^k P` for `S = ∏ s_j`, `P = ∏ (s_j + 1)` over the block starts `s_j`. -/
theorem start_prod_le {n K : ℕ} (hn : 1 ≤ n) (hper : kstepT^[K] n = n) :
    2 ^ K * ∏ i ∈ range K,
        (if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n else 1)
      ≤ 3 ^ oddCount K n * ∏ i ∈ range K,
        (if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n + 1 else 1) := by
  set S := ∏ i ∈ range K,
    (if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n else 1)
  set P := ∏ i ∈ range K,
    (if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n + 1 else 1)
  set Pa := ∏ i ∈ range K, aT (kstepT^[i] n)
  set Pb := ∏ i ∈ range K, bT (kstepT^[i] n)
  have hid : 2 ^ K * Pb = 3 ^ oddCount K n * Pa := prod_bT n K
  have hPb : 0 < Pb := by
    refine prod_pos fun i _ => ?_
    have h1 := kstepT_iterate_pos hn i
    unfold bT
    split_ifs with h
    · omega
    · rw [kstepT_of_even (by omega)]; omega
  have hle : ∏ i ∈ range K,
        ((if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n else 1)
          * aT (kstepT^[i + 1] n))
      ≤ ∏ i ∈ range K,
        ((if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n + 1 else 1)
          * bT (kstepT^[i] n)) := by
    refine prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i _ => ?_)
    rw [Function.iterate_succ_apply']
    exact start_aT_le_bT _
  rw [prod_mul_distrib, prod_mul_distrib, prod_shift_kstepT hper aT] at hle
  -- hle : S * Pa ≤ P * Pb
  have h2 : 2 ^ K * S * Pb ≤ 3 ^ oddCount K n * P * Pb := by
    calc 2 ^ K * S * Pb = 3 ^ oddCount K n * (S * Pa) := by rw [mul_right_comm, hid]; ring
      _ ≤ 3 ^ oddCount K n * (P * Pb) := Nat.mul_le_mul_left _ hle
      _ = 3 ^ oddCount K n * P * Pb := by ring
  exact Nat.le_of_mul_le_mul_right h2 hPb

/-! ### `2^k` divides the product of the `s_j + 1` -/

/-- One step of `2 (T y + 1) = 3 (y + 1)` (odd `y`), sorted by block starts and ends. -/
lemma two_adic_step (y : ℕ) :
    2 ^ (y % 2) * (if kstepT y % 2 = 1 then kstepT y + 1 else 1)
        * (if y % 2 = 1 ∧ kstepT y % 2 = 0 then kstepT y + 1 else 1)
      = 3 ^ (y % 2) * (if y % 2 = 1 then y + 1 else 1)
        * (if y % 2 = 0 ∧ kstepT y % 2 = 1 then kstepT y + 1 else 1) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have hz := kstepT_of_even h
    rcases Nat.mod_two_eq_zero_or_one (kstepT y) with h' | h' <;> simp [h, h']
  · have hz := kstepT_of_odd h
    rcases Nat.mod_two_eq_zero_or_one (kstepT y) with h' | h' <;> simp [h, h'] <;> omega

lemma prod_two_adic (n : ℕ) : ∀ K,
    2 ^ oddCount K n
        * ((∏ i ∈ range K, if kstepT (kstepT^[i] n) % 2 = 1 then kstepT (kstepT^[i] n) + 1 else 1)
          * ∏ i ∈ range K, if kstepT^[i] n % 2 = 1 ∧ kstepT (kstepT^[i] n) % 2 = 0
              then kstepT (kstepT^[i] n) + 1 else 1)
      = 3 ^ oddCount K n
        * ((∏ i ∈ range K, if kstepT^[i] n % 2 = 1 then kstepT^[i] n + 1 else 1)
          * ∏ i ∈ range K, if kstepT^[i] n % 2 = 0 ∧ kstepT (kstepT^[i] n) % 2 = 1
              then kstepT (kstepT^[i] n) + 1 else 1)
  | 0 => by simp [oddCount]
  | K + 1 => by
    simp only [prod_range_succ, oddCount_succ, pow_add]
    have ih := prod_two_adic n K
    have hs := two_adic_step (kstepT^[K] n)
    set y := kstepT^[K] n
    calc _ = (2 ^ oddCount K n * ((∏ i ∈ range K, if kstepT (kstepT^[i] n) % 2 = 1
              then kstepT (kstepT^[i] n) + 1 else 1)
            * ∏ i ∈ range K, if kstepT^[i] n % 2 = 1 ∧ kstepT (kstepT^[i] n) % 2 = 0
              then kstepT (kstepT^[i] n) + 1 else 1))
          * (2 ^ (y % 2) * (if kstepT y % 2 = 1 then kstepT y + 1 else 1)
            * (if y % 2 = 1 ∧ kstepT y % 2 = 0 then kstepT y + 1 else 1)) := by ring
      _ = _ := by rw [ih, hs]; ring

/-- `2^k ∣ ∏ (s_j + 1)` over the block starts `s_j` of a `T`-cycle with `k` odd steps. -/
theorem two_pow_dvd_start_prod {n K : ℕ} (hper : kstepT^[K] n = n) :
    2 ^ oddCount K n ∣ ∏ i ∈ range K,
      (if kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1 then kstepT^[i + 1] n + 1 else 1) := by
  have h := prod_two_adic n K
  have hsh := prod_shift_kstepT hper (fun y => if y % 2 = 1 then y + 1 else 1)
  simp only [Function.iterate_succ_apply'] at hsh ⊢
  rw [hsh] at h
  set F := ∏ i ∈ range K, if kstepT^[i] n % 2 = 1 then kstepT^[i] n + 1 else 1
  have hF : 0 < F := prod_pos fun i _ => by split_ifs <;> omega
  have h' : (2 ^ oddCount K n * ∏ i ∈ range K, if kstepT^[i] n % 2 = 1 ∧
        kstepT (kstepT^[i] n) % 2 = 0 then kstepT (kstepT^[i] n) + 1 else 1) * F
      = (3 ^ oddCount K n * ∏ i ∈ range K, if kstepT^[i] n % 2 = 0 ∧
        kstepT (kstepT^[i] n) % 2 = 1 then kstepT (kstepT^[i] n) + 1 else 1) * F := by
    rw [mul_right_comm, mul_assoc, h]; ring
  have h2 := Nat.eq_of_mul_eq_mul_right hF h'
  have hcop : Nat.Coprime (2 ^ oddCount K n) (3 ^ oddCount K n) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have h3 : 2 ^ oddCount K n ∣ 3 ^ oddCount K n * ∏ i ∈ range K, if kstepT^[i] n % 2 = 0 ∧
      kstepT (kstepT^[i] n) % 2 = 1 then kstepT (kstepT^[i] n) + 1 else 1 := ⟨_, h2.symm⟩
  exact hcop.dvd_of_dvd_mul_left h3

/-! ### Products with a large factor -/

/-- For `f ≥ N` on a nonempty `J` of size `c`: `N^(c-1) ∏ (f + 1) ≤ (N + 1)^(c-1) (∏ f + N^(c-1))`,
i.e. `∏ (1 + 1/fᵢ) ≤ (1 + 1/N)^(c-1) (1 + N^(c-1) / ∏ fᵢ)`. -/
theorem prod_succ_le {N : ℕ} {f : ℕ → ℕ} {J : Finset ℕ} (hJ : J.Nonempty)
    (hf : ∀ i ∈ J, N ≤ f i) :
    N ^ (J.card - 1) * ∏ i ∈ J, (f i + 1)
      ≤ (N + 1) ^ (J.card - 1) * (∏ i ∈ J, f i + N ^ (J.card - 1)) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a J ha hJ ih =>
    have hf' : ∀ i ∈ J, N ≤ f i := fun i hi => hf i (mem_cons_of_mem hi)
    have ih := ih hf'
    rw [card_cons, prod_cons, prod_cons]
    obtain ⟨e, he⟩ : ∃ e, J.card = e + 1 := ⟨J.card - 1, by have := hJ.card_pos; omega⟩
    rw [he, Nat.add_sub_cancel] at ih ⊢
    have hSJ : N ^ (e + 1) ≤ ∏ i ∈ J, f i := by
      rw [← he, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) hf'
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (hf a (mem_cons_self a J))
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hSJ
    rw [hu, hv]
    rw [hv] at ih
    calc N ^ (e + 1) * ((N + u + 1) * ∏ i ∈ J, (f i + 1))
        = N * (N + u + 1) * (N ^ e * ∏ i ∈ J, (f i + 1)) := by ring
      _ ≤ N * (N + u + 1) * ((N + 1) ^ e * (N ^ (e + 1) + v + N ^ e)) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ N * (N + u + 1) * ((N + 1) ^ e * (N ^ (e + 1) + v + N ^ e)) + (N + 1) ^ e * u * v :=
          Nat.le_add_right _ _
      _ = (N + 1) ^ (e + 1) * ((N + u) * (N ^ (e + 1) + v) + N ^ (e + 1)) := by ring

/-- `prod_succ_le` for any exponent `e ≥ c - 1`. -/
theorem prod_succ_le_of_card_le {N e : ℕ} {f : ℕ → ℕ} {J : Finset ℕ} (hf : ∀ i ∈ J, N ≤ f i)
    (hc : J.card ≤ e + 1) :
    N ^ e * ∏ i ∈ J, (f i + 1) ≤ (N + 1) ^ e * (∏ i ∈ J, f i + N ^ e) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [prod_empty]
    calc N ^ e * 1 ≤ (N + 1) ^ e * 1 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) e)
      _ ≤ (N + 1) ^ e * (1 + N ^ e) := Nat.mul_le_mul_left _ (by omega)
  · have h0 := prod_succ_le hJ hf
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show J.card - 1 ≤ e by omega)
    set c := J.card - 1
    set P := ∏ i ∈ J, (f i + 1)
    set S := ∏ i ∈ J, f i
    rw [hd, pow_add, pow_add]
    have hd1 : N ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hd2 : 1 ≤ (N + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    calc N ^ c * N ^ d * P = N ^ d * (N ^ c * P) := by ring
      _ ≤ N ^ d * ((N + 1) ^ c * (S + N ^ c)) := Nat.mul_le_mul_left _ h0
      _ = (N + 1) ^ c * (N ^ d * S + 1 * (N ^ c * N ^ d)) := by ring
      _ ≤ (N + 1) ^ c * ((N + 1) ^ d * S + (N + 1) ^ d * (N ^ c * N ^ d)) := by
          gcongr
      _ = (N + 1) ^ c * (N + 1) ^ d * (S + N ^ c * N ^ d) := by ring

/-! ### The size bound and the Farey argument -/

/-- **Size bound for `m`-cycles, 2-adic form.** If `T^K n = n`, all `T^i n ≥ N` and the cycle has
at most `e + 1` odd blocks, then `N^e 2^K (2^k - (N + 1)^e) ≤ (N + 1)^e 3^k 2^k`, stated without
subtraction. Compared with `mcycle_size` (`N^m 2^K ≤ (N + 1)^m 3^k`), one block is free. -/
theorem mcycle_size_two_adic {N n K e : ℕ} (hn : 1 ≤ n) (hper : kstepT^[K] n = n)
    (hbig : ∀ i, N ≤ kstepT^[i] n) (hm : oddBlocks K n ≤ e + 1) :
    N ^ e * 2 ^ K * 2 ^ oddCount K n
      ≤ (N + 1) ^ e * (3 ^ oddCount K n * 2 ^ oddCount K n + N ^ e * 2 ^ K) := by
  set k := oddCount K n
  have hS := start_prod_le hn hper
  have hdvd := two_pow_dvd_start_prod hper
  rw [← prod_filter, ← prod_filter] at hS
  rw [← prod_filter] at hdvd
  set J := (range K).filter fun i => kstepT^[i] n % 2 = 0 ∧ kstepT^[i + 1] n % 2 = 1
  have hJ : J.card ≤ e + 1 := hm
  have hC := prod_succ_le_of_card_le (f := fun i => kstepT^[i + 1] n) (fun i _ => hbig (i + 1)) hJ
  set P := ∏ i ∈ J, (kstepT^[i + 1] n + 1)
  set S := ∏ i ∈ J, kstepT^[i + 1] n
  have hP : 2 ^ k ≤ P := Nat.le_of_dvd (prod_pos fun i _ => by omega) hdvd
  set b := N ^ e
  set c := (N + 1) ^ e
  -- (*) b 2^K P ≤ c 3^k P + c b 2^K
  have hstar : b * 2 ^ K * P ≤ c * 3 ^ k * P + c * b * 2 ^ K := by
    calc b * 2 ^ K * P = 2 ^ K * (b * P) := by ring
      _ ≤ 2 ^ K * (c * (S + b)) := Nat.mul_le_mul_left _ hC
      _ = c * (2 ^ K * S) + c * b * 2 ^ K := by ring
      _ ≤ c * (3 ^ k * P) + c * b * 2 ^ K := by gcongr
      _ = c * 3 ^ k * P + c * b * 2 ^ K := by ring
  rcases le_total (b * 2 ^ K) (c * 3 ^ k) with h | h
  · calc b * 2 ^ K * 2 ^ k ≤ c * 3 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h
      _ ≤ c * 3 ^ k * 2 ^ k + c * (b * 2 ^ K) := Nat.le_add_right _ _
      _ = c * (3 ^ k * 2 ^ k + b * 2 ^ K) := by ring
  · obtain ⟨X, hX⟩ := Nat.exists_eq_add_of_le h
    rw [hX] at hstar ⊢
    have h1 : X * P ≤ c * b * 2 ^ K := by nlinarith
    have h2 : X * 2 ^ k ≤ X * P := Nat.mul_le_mul_left _ hP
    nlinarith

/-- **Bounded `m`-cycle theorem, 2-adic form.** Let `a/b < c/d` be adjacent Farey fractions with
`2^a < 3^b` and `2^c / 3^d ≥ 1 + 1/M`, and let
`(N + 1)^e M 2^k₀ + N^e (M + 1) (N + 1)^e < N^e (M + 1) 2^k₀` (roughly `(1 + 1/N)^e < 1 + 1/M`).
Then a `T`-cycle of length `K` with at most `e + 1` odd blocks, all elements `≥ N` and at least
`k₀` odd steps has at least `b + d` odd steps. -/
theorem mcycle_k_ge_of_farey_two_adic {a b c d N M e k₀ n K : ℕ} (hdet : b * c = a * d + 1)
    (hlow : 2 ^ a < 3 ^ b) (hup : (M + 1) * 3 ^ d ≤ M * 2 ^ c)
    (hNM : (N + 1) ^ e * M * 2 ^ k₀ + N ^ e * (M + 1) * (N + 1) ^ e < N ^ e * (M + 1) * 2 ^ k₀)
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hbig : ∀ i, N ≤ kstepT^[i] n)
    (hm : oddBlocks K n ≤ e + 1) (hk₀ : k₀ ≤ oddCount K n) :
    b + d ≤ oddCount K n := by
  set k := oddCount K n
  have hc := isCycle_of_kstepT_periodic hn hK hper
  have h3 : 3 ^ k < 2 ^ K := by
    have := three_pow_lt_two_pow hc
    rwa [card_odds_kstepT, card_evens_kstepT] at this
  have hk1 : 1 ≤ k := by
    have := Finset.card_pos.2 (odds_nonempty hc)
    rwa [card_odds_kstepT] at this
  have hsz := mcycle_size_two_adic hn hper hbig hm
  have hak := mul_lt_of_pow hk1 hlow h3
  rcases farey_or hdet hak with h | ⟨s, t, hs, hKs, hks⟩
  · exact h
  · exfalso
    have hM1 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0
        have : 0 < 3 ^ d := by positivity
        simp at hup
      · exact h0
    have hL := lattice_ge hlow.le hup hKs hks
    set B := N ^ e
    set C := (N + 1) ^ e
    set T := 2 ^ k
    -- the condition at `k₀` gives it at `k`: `C M T + B (M + 1) C < B (M + 1) T`
    have hT0 : 2 ^ k₀ ≤ T := Nat.pow_le_pow_right (by norm_num) hk₀
    have hD : C * M < B * (M + 1) := by
      by_contra hge
      have : B * (M + 1) * 2 ^ k₀ ≤ C * M * 2 ^ k₀ := Nat.mul_le_mul_right _ (not_lt.1 hge)
      omega
    obtain ⟨D, hDe⟩ := Nat.exists_eq_add_of_lt hD
    have hcondT : C * M * T + B * (M + 1) * C < B * (M + 1) * T := by
      rw [hDe] at hNM ⊢
      have : (D + 1) * 2 ^ k₀ ≤ (D + 1) * T := Nat.mul_le_mul_left _ hT0
      nlinarith
    have hCT : C < T := by
      by_contra hge
      have : B * (M + 1) * T ≤ B * (M + 1) * C := Nat.mul_le_mul_left _ (not_lt.1 hge)
      omega
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_lt hCT
    -- size: B 2^K w ≤ C 3^k (C + w + 1)
    have hsz' : B * 2 ^ K * (w + 1) ≤ C * 3 ^ k * T := by
      rw [hw] at hsz ⊢
      nlinarith
    -- lattice: (M + 1)^s 3^k ≤ M^s 2^K
    have h5 : B * (w + 1) * ((M + 1) ^ s * 3 ^ k) ≤ C * T * M ^ s * 3 ^ k := by
      calc B * (w + 1) * ((M + 1) ^ s * 3 ^ k) ≤ B * (w + 1) * (M ^ s * 2 ^ K) :=
            Nat.mul_le_mul_left _ hL
        _ = M ^ s * (B * 2 ^ K * (w + 1)) := by ring
        _ ≤ M ^ s * (C * 3 ^ k * T) := Nat.mul_le_mul_left _ hsz'
        _ = C * T * M ^ s * 3 ^ k := by ring
    have h6 : B * (w + 1) * (M + 1) ^ s ≤ C * T * M ^ s := by
      have h3k : 0 < 3 ^ k := by positivity
      exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc] at h5 ⊢; linarith) h3k
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h7 : (M + 1) * M ^ s' ≤ (M + 1) ^ (s' + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s')
    have h8 : B * (w + 1) * (M + 1) * M ^ s' ≤ C * T * M * M ^ s' := by
      calc B * (w + 1) * (M + 1) * M ^ s' = B * (w + 1) * ((M + 1) * M ^ s') := by ring
        _ ≤ B * (w + 1) * (M + 1) ^ (s' + 1) := Nat.mul_le_mul_left _ h7
        _ ≤ C * T * M ^ (s' + 1) := h6
        _ = C * T * M * M ^ s' := by ring
    have h9 := Nat.le_of_mul_le_mul_right h8 (by positivity)
    -- h9 : B (w + 1) (M + 1) ≤ C T M, but T = C + w + 1 and `hcondT`
    rw [hw] at hcondT h9
    have e1 : B * (M + 1) * (C + (w + 1)) = B * (M + 1) * C + B * (w + 1) * (M + 1) := by ring
    have e2 : C * (C + (w + 1)) * M = C * M * (C + (w + 1)) := by ring
    linarith

/-- **No nontrivial `m`-cycle below the Farey bound, 2-adic form.** If every `1 ≤ y < N` reaches
`1` and every nontrivial cycle with at most `e + 1` odd blocks has at least `k₀` odd steps, then a
`T`-cycle with at most `e + 1` odd blocks and fewer than `b + d` odd steps consists of numbers
reaching `1`. -/
theorem reachesOne_of_mcycle_two_adic {a b c d N M e k₀ n K : ℕ} (hdet : b * c = a * d + 1)
    (hlow : 2 ^ a < 3 ^ b) (hup : (M + 1) * 3 ^ d ≤ M * 2 ^ c)
    (hNM : (N + 1) ^ e * M * 2 ^ k₀ + N ^ e * (M + 1) * (N + 1) ^ e < N ^ e * (M + 1) * 2 ^ k₀)
    (hsmall : ∀ y, 1 ≤ y → y < N → ReachesOne y) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ e + 1)
    (hk₀ : ¬ ReachesOne n → k₀ ≤ oddCount K n) (hk : oddCount K n < b + d) :
    ReachesOne n := by
  by_contra hr
  have hbig : ∀ i, N ≤ kstepT^[i] n := by
    intro i
    by_contra hlt
    have h1 := hsmall _ (kstepT_iterate_pos hn i) (by omega)
    rw [kstepT_iterate_eq_step] at h1
    exact hr (ReachesOne.of_iterate h1)
  have := mcycle_k_ge_of_farey_two_adic hdet hlow hup hNM hn hK hper hbig hm (hk₀ hr)
  omega

/-! ### From the verification below `1024` -/

/-- Bootstrap: a nontrivial `T`-cycle with at most `11` odd blocks has at least `94` odd steps
(`reachesOne_of_mcycle` with `84/53 < log₂ 3 < 65/41`). -/
theorem oddCount_ge_94_of_blocks_le_11 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 11) (hr : ¬ ReachesOne n) :
    94 ≤ oddCount K n := by
  by_contra hlt
  exact hr (reachesOne_of_mcycle (a := 84) (b := 53) (c := 65) (d := 41) (N := 1024) (M := 87)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ h1 h2 => reachesOne_lt_1024 h1 h2) hn hK hper hm (by omega))

/-- With the verification of all `n < 1024`: a `T`-cycle with at most `2` odd blocks and fewer
than `1636` odd steps consists of numbers reaching `1`. -/
theorem reachesOne_of_mcycle_two {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 2) (hk : oddCount K n < 1636) :
    ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 1054) (b := 665) (c := 1539) (d := 971) (N := 1024)
    (M := 1022) (e := 1) (k₀ := 94) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ h1 h2 => reachesOne_lt_1024 h1 h2) hn hK hper hm
    (oddCount_ge_94_of_blocks_le_11 hn hK hper (by omega)) (by omega)

/-- At most `4` odd blocks: no nontrivial cycle with fewer than `306` odd steps. -/
theorem reachesOne_of_mcycle_four {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 4) (hk : oddCount K n < 306) :
    ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 84) (b := 53) (c := 401) (d := 253) (N := 1024)
    (M := 322) (e := 3) (k₀ := 94) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ h1 h2 => reachesOne_lt_1024 h1 h2) hn hK hper hm
    (oddCount_ge_94_of_blocks_le_11 hn hK hper (by omega)) (by omega)

/-- At most `6` odd blocks: no nontrivial cycle with fewer than `253` odd steps. -/
theorem reachesOne_of_mcycle_six {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 6) (hk : oddCount K n < 253) :
    ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 84) (b := 53) (c := 317) (d := 200) (N := 1024)
    (M := 192) (e := 5) (k₀ := 94) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ h1 h2 => reachesOne_lt_1024 h1 h2) hn hK hper hm
    (oddCount_ge_94_of_blocks_le_11 hn hK hper (by omega)) (by omega)

/-- At most `8` odd blocks: no nontrivial cycle with fewer than `200` odd steps. -/
theorem reachesOne_of_mcycle_eight {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 8) (hk : oddCount K n < 200) :
    ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 84) (b := 53) (c := 233) (d := 147) (N := 1024)
    (M := 137) (e := 7) (k₀ := 94) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ h1 h2 => reachesOne_lt_1024 h1 h2) hn hK hper hm
    (oddCount_ge_94_of_blocks_le_11 hn hK hper (by omega)) (by omega)

end Collatz
