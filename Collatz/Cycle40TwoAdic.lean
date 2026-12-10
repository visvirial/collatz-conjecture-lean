import Collatz.Cycle40
import Collatz.MCycleTwoAdic

/-!
# `m`-cycles from the verifications below `7.28 · 10^9` and `2^40`, 2-adic form

`Collatz.MCycleTwoAdic` removes one block from the Simons–de Weger size bound: an `m`-cycle with
all elements `≥ N` and `k` odd steps satisfies
`N^(m-1) 2^K (2^k - (N + 1)^(m-1)) ≤ (N + 1)^(m-1) 3^k 2^k`, because the block starts `s_j` satisfy
`2^k ∣ ∏ (s_j + 1)`. With the same Farey pairs as `CollatzBig.MCycle` and `Collatz.Cycle40`, every
row of their tables extends by one block (`(1 + 1/N)^(m-1) < 1 + 1/M` instead of
`(1 + 1/N)^m < 1 + 1/M`). The certificates come from `Collatz.Log23Chain`. The needed lower bound
`k ≥ k₀` (`2^k₀` somewhat above `(N + 1)^(m-1) M`) comes from `Collatz.reachesOne_of_mcycle` with a
coarser pair (`oddCount_ge_of_ext`, `oddCount_ge_of_h40`).

The verifications are hypotheses here: `hExt` (all `2 ≤ n < 7281311744` descend) is discharged by
`CollatzBig.Ext.descends_below` in `CollatzBig.MCycleTwoAdic`, `h40` (all `2 ≤ n < 2^40`) by
`CollatzBig.Big40.descends_below` in `CollatzBig.Cycle40TwoAdic`.

| `N` | odd blocks `m ≤` (was) | no nontrivial cycle with `k <` |
| --- | --- | --- |
| `7281311744` | `14` (`13`) | `397573379` |
| | `39` (`38`) | `171928773` |
| | `64` (`63`) | `118212940` |
| | `89` (`88`) | `64497107` |
| | `470` (`469`) | `10781274` |
| `2^40` | `7` (`6`) | `137528045312` |
| | `12` (`11`) | `72057431991` |
| | `117` (`116`) | `6586818670` |
| | `1968` (`1967`) | `397573379` |
| | `5786` (`5785`) | `171928773` |
| | `9604` (`9603`) | `118212940` |
| | `13422` (`13421`) | `64497107` |
-/

namespace Collatz

open PowRatio Log23Chain

namespace ExtTwoAdic

/-- From the verification below `7281311744`: every `1 ≤ y < 7281311744` reaches `1`. -/
theorem reachesOne_below (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n) :
    ∀ y, 1 ≤ y → y < 7281311744 → ReachesOne y := fun y h1 hy =>
  reachesOne_of_descends_below 7281311743 (fun m hm hm' => hExt m hm (by omega)) y h1
    (by omega)

/-- Bootstrap: a nontrivial `T`-cycle with at most `26683` odd blocks has at least `190537` odd
steps (`reachesOne_of_mcycle` with `176251/111202 < log₂ 3 < 125743/79335`). -/
theorem oddCount_ge_of_ext (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n) {n K : ℕ} (hn : 1 ≤ n)
    (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 26683) (hr : ¬ ReachesOne n) :
    190537 ≤ oddCount K n := by
  by_contra hlt
  exact hr (reachesOne_of_mcycle (a := 176251) (b := 111202) (c := 125743) (d := 79335)
    (N := 7281311744) (M := 272872) (by norm_num)
    (two_pow_lt_of_hi hi_176251_111202 (by norm_num))
    (up_of_lo lo_125743_79335 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm (by omega))

/-- At most `14` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_14 (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 14)
    (hk : oddCount K n < 397573379) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 357638239) (b := 225644606) (c := 272500658)
    (d := 171928773) (N := 7281311744) (M := 558903956) (e := 13) (k₀ := 500) (by norm_num)
    (two_pow_lt_of_hi hi_357638239_225644606 (by norm_num))
    (up_of_lo lo_272500658_171928773 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_ext hExt hn hK hper (by omega) hr)) (by omega)

/-- At most `39` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_39 (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 39)
    (hk : oddCount K n < 171928773) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 187363077)
    (d := 118212940) (N := 7281311744) (M := 190048850) (e := 38) (k₀ := 1300) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_187363077_118212940 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_ext hExt hn hK hper (by omega) hr)) (by omega)

/-- At most `64` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_64 (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 64)
    (hk : oddCount K n < 118212940) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 102225496)
    (d := 64497107) (N := 7281311744) (M := 114489913) (e := 63) (k₀ := 2100) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_102225496_64497107 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_ext hExt hn hK hper (by omega) hr)) (by omega)

/-- At most `89` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_89 (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 89)
    (hk : oddCount K n < 64497107) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 17087915)
    (d := 10781274) (N := 7281311744) (M := 81920325) (e := 88) (k₀ := 2950) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_17087915_10781274 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_ext hExt hn hK hper (by omega) hr)) (by omega)

/-- At most `470` odd blocks: no nontrivial cycle with fewer than `10781274` odd steps. -/
theorem reachesOne_of_blocks_le_470 (hExt : ∀ n, 2 ≤ n → n < 7281311744 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 470)
    (hk : oddCount K n < 10781274) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 16785921) (b := 10590737) (c := 301994)
    (d := 190537) (N := 7281311744) (M := 15502073) (e := 469) (k₀ := 15500) (by norm_num)
    (two_pow_lt_of_hi hi_16785921_10590737 (by norm_num))
    (up_of_lo lo_301994_190537 (by norm_num) (by norm_num)) (by decide +kernel)
    (reachesOne_below hExt) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_ext hExt hn hK hper (by omega) hr)) (by omega)

end ExtTwoAdic

namespace Cycle40TwoAdic

/-- Bootstrap: a nontrivial `T`-cycle with at most `70926` odd blocks has at least `10781274` odd
steps (`reachesOne_of_mcycle` with `16785921/10590737 < log₂ 3 < 301994/190537`). -/
theorem oddCount_ge_of_h40 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n) {n K : ℕ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 70926)
    (hr : ¬ ReachesOne n) : 10781274 ≤ oddCount K n := by
  by_contra hlt
  exact hr (reachesOne_of_mcycle (a := 16785921) (b := 10590737) (c := 301994) (d := 190537)
    (N := 1099511627776) (M := 15502073) (by norm_num)
    (two_pow_lt_of_hi hi_16785921_10590737 (by norm_num))
    (up_of_lo lo_301994_190537 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm (by omega))

/-- At most `7` odd blocks: no nontrivial cycle with fewer than `137528045312` odd steps. -/
theorem reachesOne_of_blocks_le_7 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 7)
    (hk : oddCount K n < 137528045312) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 103768467013) (b := 65470613321) (c := 114208327604)
    (d := 72057431991) (N := 1099511627776) (M := 181458890056) (e := 6) (k₀ := 300) (by norm_num)
    (two_pow_lt_of_hi hi_103768467013_65470613321 (by norm_num))
    (up_of_lo lo_114208327604_72057431991 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `12` odd blocks: no nontrivial cycle with fewer than `72057431991` odd steps. -/
theorem reachesOne_of_blocks_le_12 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 12)
    (hk : oddCount K n < 72057431991) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 103768467013) (b := 65470613321) (c := 10439860591)
    (d := 6586818670) (N := 1099511627776) (M := 98783722252) (e := 11) (k₀ := 500) (by norm_num)
    (two_pow_lt_of_hi hi_103768467013_65470613321 (by norm_num))
    (up_of_lo lo_10439860591_6586818670 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `117` odd blocks: no nontrivial cycle with fewer than `6586818670` odd steps. -/
theorem reachesOne_of_blocks_le_117 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 117)
    (hk : oddCount K n < 6586818670) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 9809721694) (b := 6189245291) (c := 630138897)
    (d := 397573379) (N := 1099511627776) (M := 9447912336) (e := 116) (k₀ := 4700) (by norm_num)
    (two_pow_lt_of_hi hi_9809721694_6189245291 (by norm_num))
    (up_of_lo lo_630138897_397573379 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `1968` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_1968 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 1968)
    (hk : oddCount K n < 397573379) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 357638239) (b := 225644606) (c := 272500658)
    (d := 171928773) (N := 1099511627776) (M := 558903956) (e := 1967) (k₀ := 80600) (by norm_num)
    (two_pow_lt_of_hi hi_357638239_225644606 (by norm_num))
    (up_of_lo lo_272500658_171928773 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `5786` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_5786 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 5786)
    (hk : oddCount K n < 171928773) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 187363077)
    (d := 118212940) (N := 1099511627776) (M := 190048850) (e := 5785) (k₀ := 237100) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_187363077_118212940 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `9604` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_9604 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 9604)
    (hk : oddCount K n < 118212940) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 102225496)
    (d := 64497107) (N := 1099511627776) (M := 114489913) (e := 9603) (k₀ := 393700) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_102225496_64497107 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

/-- At most `13422` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_13422 (h40 : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n)
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 13422)
    (hk : oddCount K n < 64497107) : ReachesOne n :=
  reachesOne_of_mcycle_two_adic (a := 85137581) (b := 53715833) (c := 17087915)
    (d := 10781274) (N := 1099511627776) (M := 81920325) (e := 13421) (k₀ := 550200) (by norm_num)
    (two_pow_lt_of_hi hi_85137581_53715833 (by norm_num))
    (up_of_lo lo_17087915_10781274 (by norm_num) (by norm_num)) (by decide +kernel)
    (Cycle40.reachesOne_below h40) hn hK hper hm
    (fun hr => le_trans (by norm_num) (oddCount_ge_of_h40 h40 hn hK hper (by omega) hr)) (by omega)

end Cycle40TwoAdic

end Collatz
