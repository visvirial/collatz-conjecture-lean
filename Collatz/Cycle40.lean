import Collatz.Log23Chain
import Collatz.MCycle
import Collatz.Descent

/-!
# Circuits and `m`-cycles from the verification below `2^40`

The theorems of `Collatz.Circuit` and `Collatz.MCycle` turn a verified range `n < N` and one
Farey pair `a/b < log₂ 3 < c/d` into a lower bound `k ≥ b + d` on the number of odd steps. This
file applies them with `N = 2^40 = 1099511627776`, taking the verification
(`CollatzBig.Big40.descends_below`) as the hypothesis `h40`; `CollatzBig.Cycle40` discharges it.
The certificates `2^a < 3^b` and `(M + 1) 3^d ≤ M 2^c` come from `Collatz.Log23Chain` (exponents
up to `3.8 · 10^12`, far beyond the split-power certificates of `CollatzBig.CircuitCert`).

**Circuits.** A circuit with `k` odd steps starts at `n ≡ -1 (mod 2^k)` (`IsCircuit.two_pow_dvd`),
so `n ≥ 2^k - 1`. This replaces the integrality check of `circuit_k_ge_of_farey'`, which is out of
reach for exponents of this size: in the Farey argument, the lattice points `s (c, d) - t (a, b)`
with `s < S` have `k ≥ min_{1 ≤ s < S} (s d mod b)`, hence a huge `n`, and those with `s ≥ S`
are excluded by the size bound as soon as `2^c / 3^d ≥ 1 + 1/(S N)`
(`circuit_k_ge_of_farey_two_adic`). With `S = 2` and the pair
`1193652440098/753110839881 < log₂ 3 < 3798934114911/2396860564955` every circuit with fewer than
`3149971404836` odd steps is `1 → 2 → 1` (`Cycle40.no_circuit`).

**`m`-cycles.** `Collatz.reachesOne_of_mcycle` with `(1 + 1/N)^m < 1 + 1/M`
(parameters: `scripts/log23_chain.py --params`):

| odd blocks `m ≤` | Farey pair `a/b < log₂ 3 < c/d` | `M` | no cycle with `k <` |
| --- | --- | --- | --- |
| `6`     | `103768467013/65470613321 < 114208327604/72057431991` | `181458890056` | `137528045312` |
| `11`    | `103768467013/65470613321 < 10439860591/6586818670`   | `98783722252`  | `72057431991`  |
| `116`   | `9809721694/6189245291 < 630138897/397573379`         | `9447912336`   | `6586818670`   |
| `1967`  | `357638239/225644606 < 272500658/171928773`           | `558903956`    | `397573379`    |
| `5785`  | `85137581/53715833 < 187363077/118212940`             | `190048850`    | `171928773`    |
| `9603`  | `85137581/53715833 < 102225496/64497107`              | `114489913`    | `118212940`    |
| `13421` | `85137581/53715833 < 17087915/10781274`               | `81920325`     | `64497107`     |

(Every nontrivial cycle has `k ≥ 10781274` by `CollatzBig.Big40.odds_card_ge`; the next upper
fraction `301994/190537` only reaches that bound, so `13421` is the largest `m` for which this
method says more.)
-/

namespace Collatz

/-- A circuit with `k` odd steps starts at `n ≡ -1 (mod 2^k)`. -/
theorem IsCircuit.two_pow_dvd {n k l : ℕ} (hc : IsCircuit n k l) : 2 ^ k ∣ n + 1 := by
  have h1 := odd_run k hc.2.2.1
  have hcop : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow k k (by norm_num)
  exact hcop.dvd_of_dvd_mul_left ⟨kstepT^[k] n + 1, by rw [← h1]⟩

lemma IsCircuit.two_pow_le {n k l : ℕ} (hc : IsCircuit n k l) : 2 ^ k ≤ n + 1 :=
  Nat.le_of_dvd (by omega) hc.two_pow_dvd

/-- **Bounded Steiner theorem, 2-adic form.** Let `a/b < c/d` be adjacent Farey fractions with
`2^a < 3^b` and `2^c / 3^d ≥ 1 + 1/M`, `M ≤ S N`. If `s d mod b ≥ k₀` for `1 ≤ s < S` and
`2^k₀ > M`, then every circuit with `n ≥ N` has `k ≥ b + d` odd steps. -/
theorem circuit_k_ge_of_farey_two_adic {a b c d N M S k₀ n k l : ℕ} (hdet : b * c = a * d + 1)
    (hlow : 2 ^ a < 3 ^ b) (hup : (M + 1) * 3 ^ d ≤ M * 2 ^ c) (hMS : M ≤ S * N)
    (hS : ∀ s < S, 1 ≤ s → k₀ ≤ s * d % b) (hk₀ : M + 1 ≤ 2 ^ k₀) (hc : IsCircuit n k l)
    (hn : N ≤ n) : b + d ≤ k := by
  have hak := mul_lt_of_pow hc.1 hlow hc.three_pow_lt
  rcases farey_or hdet hak with h | ⟨s, t, hs, hK, hk⟩
  · exact h
  · rcases Nat.lt_or_ge s S with hsS | hsS
    · -- `k = s d - t b`, so `k ≥ k mod b = s d mod b ≥ k₀` and `n + 1 ≥ 2^k ≥ M + 1`
      have hkmod : k % b = s * d % b := by
        rw [mul_comm s d, ← hk, Nat.add_mul_mod_self_left]
      have hk₀k : k₀ ≤ k := (hS s hsS hs).trans (hkmod ▸ Nat.mod_le k b)
      have h2 := hc.two_pow_le
      have h3 : 2 ^ k₀ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk₀k
      exact (size_excl hlow.le hup hs hK hk (hc.size le_rfl)
        (by nlinarith)).elim
    · exact (size_excl hlow.le hup hs hK hk (hc.size hn)
        (hMS.trans (Nat.mul_le_mul_right N hsS))).elim

/-- **No nontrivial circuit below the Farey bound** (2-adic form): if every `1 ≤ y < N` reaches
`1`, a circuit with fewer than `b + d` odd steps is `1 → 2 → 1`. -/
theorem no_circuit_of_farey_two_adic {a b c d N M S k₀ n k l : ℕ} (hdet : b * c = a * d + 1)
    (hlow : 2 ^ a < 3 ^ b) (hup : (M + 1) * 3 ^ d ≤ M * 2 ^ c) (hMS : M ≤ S * N)
    (hS : ∀ s < S, 1 ≤ s → k₀ ≤ s * d % b) (hk₀ : M + 1 ≤ 2 ^ k₀)
    (hsmall : ∀ y, 1 ≤ y → y < N → ReachesOne y) (hc : IsCircuit n k l) (hk : k < b + d) :
    n = 1 ∧ k = 1 ∧ l = 1 := by
  have hn1 : n = 1 := by
    by_cases hr : ReachesOne n
    · exact hc.eq_one_of_reachesOne hr
    · have hn : N ≤ n := by
        by_contra hlt
        exact hr (hsmall n hc.pos (by omega))
      have := circuit_k_ge_of_farey_two_adic hdet hlow hup hMS hS hk₀ hc hn
      omega
  subst hn1
  exact ⟨rfl, isCircuit_one_iff.1 hc⟩

namespace Cycle40

open PowRatio Log23Chain

/-- From the verification below `2^40`: every `1 ≤ y < 2^40` reaches `1`. -/
theorem reachesOne_below (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n) :
    ∀ y, 1 ≤ y → y < 1099511627776 → ReachesOne y := fun y h1 hy =>
  reachesOne_of_descends_below 1099511627775 (fun m hm hm' => h40 m hm (by omega)) y h1
    (by omega)

/-- **Bounded Steiner theorem from `n < 2^40`.** Every circuit with fewer than `3149971404836`
odd steps is the trivial circuit `1 → 2 → 1`. -/
theorem no_circuit (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n) {n k l : ℕ}
    (hc : IsCircuit n k l) (hk : k < 3149971404836) : n = 1 ∧ k = 1 ∧ l = 1 :=
  no_circuit_of_farey_two_adic (a := 1193652440098) (b := 753110839881) (c := 3798934114911)
    (d := 2396860564955) (N := 1099511627776) (M := 1845794027411) (S := 2) (k₀ := 41)
    (by norm_num) (two_pow_lt_of_hi hi_1193652440098_753110839881 (by norm_num))
    (up_of_lo lo_3798934114911_2396860564955 (by norm_num) (by norm_num)) (by norm_num)
    (by decide) (by norm_num) (reachesOne_below h40) hc (by omega)

/-- A circuit with fewer than `3149971404836` odd steps reaches `1`. -/
theorem reachesOne_of_circuit (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n) {n k l : ℕ}
    (hc : IsCircuit n k l) (hk : k < 3149971404836) : ReachesOne n := by
  rw [(no_circuit h40 hc hk).1]
  exact reachesOne_one

/-- At most `6` odd blocks: no nontrivial cycle with fewer than `137528045312` odd steps. -/
theorem reachesOne_of_blocks_le_6 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 6)
    (hk : oddCount K n < 137528045312) : ReachesOne n :=
  reachesOne_of_mcycle (a := 103768467013) (b := 65470613321) (c := 114208327604)
    (d := 72057431991) (N := 1099511627776) (M := 181458890056) (by norm_num)
    (two_pow_lt_of_hi hi_103768467013_65470613321 (by norm_num))
    (up_of_lo lo_114208327604_72057431991 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `11` odd blocks: no nontrivial cycle with fewer than `72057431991` odd steps. -/
theorem reachesOne_of_blocks_le_11 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 11)
    (hk : oddCount K n < 72057431991) : ReachesOne n :=
  reachesOne_of_mcycle (a := 103768467013) (b := 65470613321) (c := 10439860591)
    (d := 6586818670) (N := 1099511627776) (M := 98783722252) (by norm_num)
    (two_pow_lt_of_hi hi_103768467013_65470613321 (by norm_num))
    (up_of_lo lo_10439860591_6586818670 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `116` odd blocks: no nontrivial cycle with fewer than `6586818670` odd steps. -/
theorem reachesOne_of_blocks_le_116 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 116)
    (hk : oddCount K n < 6586818670) : ReachesOne n :=
  reachesOne_of_mcycle (a := 9809721694) (b := 6189245291) (c := 630138897)
    (d := 397573379) (N := 1099511627776) (M := 9447912336) (by norm_num)
    (two_pow_lt_of_hi hi_9809721694_6189245291 (by norm_num))
    (up_of_lo lo_630138897_397573379 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `1967` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_1967 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 1967)
    (hk : oddCount K n < 397573379) : ReachesOne n :=
  reachesOne_of_mcycle (a := 357638239) (b := 225644606) (c := 272500658)
    (d := 171928773) (N := 1099511627776) (M := 558903956) (by norm_num)
    (two_pow_lt_of_hi hi_357638239_225644606 (by norm_num))
    (up_of_lo lo_272500658_171928773 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `5785` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_5785 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 5785)
    (hk : oddCount K n < 171928773) : ReachesOne n :=
  reachesOne_of_mcycle (a := 85137581) (b := 53715833) (c := 187363077)
    (d := 118212940) (N := 1099511627776) (M := 190048850) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_187363077_118212940 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `9603` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_9603 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 9603)
    (hk : oddCount K n < 118212940) : ReachesOne n :=
  reachesOne_of_mcycle (a := 85137581) (b := 53715833) (c := 102225496)
    (d := 64497107) (N := 1099511627776) (M := 114489913) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_102225496_64497107 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- At most `13421` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_13421 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 13421)
    (hk : oddCount K n < 64497107) : ReachesOne n :=
  reachesOne_of_mcycle (a := 85137581) (b := 53715833) (c := 17087915)
    (d := 10781274) (N := 1099511627776) (M := 81920325) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_17087915_10781274 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below h40) hn hK hper hm (by omega)

/-- **Bounded Simons–de Weger theorem from `n < 2^40`** (`m ≤ 68`): a `T`-cycle with at most `68`
odd blocks and fewer than `6586818670` odd steps consists of numbers reaching `1`. -/
theorem reachesOne_of_blocks_le_68 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 68)
    (hk : oddCount K n < 6586818670) : ReachesOne n :=
  reachesOne_of_blocks_le_116 h40 hn hK hper (by omega) hk

end Cycle40

end Collatz
