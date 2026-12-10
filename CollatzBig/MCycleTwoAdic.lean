import CollatzBig.Ext
import Collatz.Cycle40TwoAdic

/-!
# `m`-cycles from the verification below `7281311744`, 2-adic form

`Collatz.ExtTwoAdic` with its hypothesis discharged by `CollatzBig.Ext.descends_below`. The block
starts `s_j` of a cycle with `k` odd steps satisfy `2^k ∣ ∏ (s_j + 1)` (`Collatz.MCycleTwoAdic`), so
one block drops out of the size bound and every row of `CollatzBig.MCycle` extends by one block:

| odd blocks `m ≤` | `14` | `39` | `64` | `89` | `470` |
| --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with fewer odd steps than | `397573379` | `171928773` | `118212940` | `64497107` | `10781274` |

Compiled by `scripts/assemble_ext.sh`; axiom audit in `CollatzBig/MCycleTwoAdicAudit.lean`.
-/

namespace CollatzBig.MCycleTwoAdic

open Collatz

/-- At most `14` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_14 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 14) (hk : oddCount K n < 397573379) :
    ReachesOne n :=
  Collatz.ExtTwoAdic.reachesOne_of_blocks_le_14
    CollatzBig.Ext.descends_below hn hK hper hm hk

/-- At most `39` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_39 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 39) (hk : oddCount K n < 171928773) :
    ReachesOne n :=
  Collatz.ExtTwoAdic.reachesOne_of_blocks_le_39
    CollatzBig.Ext.descends_below hn hK hper hm hk

/-- At most `64` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_64 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 64) (hk : oddCount K n < 118212940) :
    ReachesOne n :=
  Collatz.ExtTwoAdic.reachesOne_of_blocks_le_64
    CollatzBig.Ext.descends_below hn hK hper hm hk

/-- At most `89` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_89 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 89) (hk : oddCount K n < 64497107) :
    ReachesOne n :=
  Collatz.ExtTwoAdic.reachesOne_of_blocks_le_89
    CollatzBig.Ext.descends_below hn hK hper hm hk

/-- At most `470` odd blocks: no nontrivial cycle with fewer than `10781274` odd steps. -/
theorem reachesOne_of_blocks_le_470 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 470) (hk : oddCount K n < 10781274) :
    ReachesOne n :=
  Collatz.ExtTwoAdic.reachesOne_of_blocks_le_470
    CollatzBig.Ext.descends_below hn hK hper hm hk

end CollatzBig.MCycleTwoAdic
