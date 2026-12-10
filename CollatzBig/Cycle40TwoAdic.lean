import CollatzBig.Big40
import Collatz.Cycle40TwoAdic

/-!
# `m`-cycles from the verification below `2^40`, 2-adic form

`Collatz.Cycle40TwoAdic` with its hypothesis discharged by `CollatzBig.Big40.descends_below`. The
block starts `s_j` of a cycle with `k` odd steps satisfy `2^k ∣ ∏ (s_j + 1)`
(`Collatz.MCycleTwoAdic`), so one block drops out of the size bound and every row of
`CollatzBig.Cycle40` extends by one block:

| odd blocks `m ≤` | `7` | `12` | `117` | `1968` | `5786` | `9604` | `13422` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with fewer odd steps than | `137528045312` | `72057431991` | `6586818670` | `397573379` | `171928773` | `118212940` | `64497107` |

Compiled by `scripts/big40_build.sh` after `CollatzBig.Big40`; axiom audit in
`CollatzBig/Cycle40TwoAdicAudit.lean`.
-/

namespace CollatzBig.Cycle40TwoAdic

open Collatz

/-- At most `7` odd blocks: no nontrivial cycle with fewer than `137528045312` odd steps. -/
theorem reachesOne_of_blocks_le_7 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 7) (hk : oddCount K n < 137528045312) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_7
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `12` odd blocks: no nontrivial cycle with fewer than `72057431991` odd steps. -/
theorem reachesOne_of_blocks_le_12 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 12) (hk : oddCount K n < 72057431991) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_12
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `117` odd blocks: no nontrivial cycle with fewer than `6586818670` odd steps. -/
theorem reachesOne_of_blocks_le_117 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 117) (hk : oddCount K n < 6586818670) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_117
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `1968` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_1968 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 1968) (hk : oddCount K n < 397573379) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_1968
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `5786` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_5786 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 5786) (hk : oddCount K n < 171928773) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_5786
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `9604` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_9604 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 9604) (hk : oddCount K n < 118212940) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_9604
    CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `13422` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_13422 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 13422) (hk : oddCount K n < 64497107) :
    ReachesOne n :=
  Collatz.Cycle40TwoAdic.reachesOne_of_blocks_le_13422
    CollatzBig.Big40.descends_below hn hK hper hm hk

end CollatzBig.Cycle40TwoAdic
