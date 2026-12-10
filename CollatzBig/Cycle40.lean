import CollatzBig.Big40
import Collatz.Cycle40

/-!
# Circuits and `m`-cycles from the verification below `2^40`

`Collatz.Cycle40` derives bounded forms of Steiner's theorem (circuits) and of Simons–de Weger's
theorem (`m`-cycles) from the hypothesis that every `2 ≤ n < 2^40` descends; here it is
discharged by `CollatzBig.Big40.descends_below`. Compiled with `lean -o` after `CollatzBig.Big40`
(`scripts/big40_build.sh`); axiom audit in `CollatzBig/Cycle40Audit.lean`.

| odd blocks `m ≤` | 1 (circuits) | 6 | 11 | 68 | 116 | 1967 | 5785 | 9603 | 13421 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with fewer odd steps than | 3149971404836 | 137528045312 | 72057431991 | 6586818670 | 6586818670 | 397573379 | 171928773 | 118212940 | 64497107 |
-/

namespace CollatzBig.Cycle40

open Collatz

/-- **Bounded Steiner theorem.** Every circuit with fewer than `3149971404836` odd steps is the
trivial circuit `1 → 2 → 1`. -/
theorem no_circuit {n k l : ℕ} (hc : IsCircuit n k l) (hk : k < 3149971404836) :
    n = 1 ∧ k = 1 ∧ l = 1 :=
  Collatz.Cycle40.no_circuit CollatzBig.Big40.descends_below hc hk

/-- A circuit with fewer than `3149971404836` odd steps reaches `1`. -/
theorem reachesOne_of_circuit {n k l : ℕ} (hc : IsCircuit n k l) (hk : k < 3149971404836) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_circuit CollatzBig.Big40.descends_below hc hk

/-- At most `6` odd blocks: no nontrivial cycle with fewer than `137528045312` odd steps. -/
theorem reachesOne_of_blocks_le_6 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 6) (hk : oddCount K n < 137528045312) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_6 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `11` odd blocks: no nontrivial cycle with fewer than `72057431991` odd steps. -/
theorem reachesOne_of_blocks_le_11 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 11) (hk : oddCount K n < 72057431991) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_11 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- **Bounded Simons–de Weger theorem** (`m ≤ 68`): a `T`-cycle with at most `68` odd blocks and
fewer than `6586818670` odd steps consists of numbers reaching `1`. -/
theorem reachesOne_of_blocks_le_68 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 68) (hk : oddCount K n < 6586818670) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_68 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `116` odd blocks: no nontrivial cycle with fewer than `6586818670` odd steps. -/
theorem reachesOne_of_blocks_le_116 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 116) (hk : oddCount K n < 6586818670) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_116 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `1967` odd blocks: no nontrivial cycle with fewer than `397573379` odd steps. -/
theorem reachesOne_of_blocks_le_1967 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 1967) (hk : oddCount K n < 397573379) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_1967 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `5785` odd blocks: no nontrivial cycle with fewer than `171928773` odd steps. -/
theorem reachesOne_of_blocks_le_5785 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 5785) (hk : oddCount K n < 171928773) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_5785 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `9603` odd blocks: no nontrivial cycle with fewer than `118212940` odd steps. -/
theorem reachesOne_of_blocks_le_9603 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 9603) (hk : oddCount K n < 118212940) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_9603 CollatzBig.Big40.descends_below hn hK hper hm hk

/-- At most `13421` odd blocks: no nontrivial cycle with fewer than `64497107` odd steps. -/
theorem reachesOne_of_blocks_le_13421 {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 13421) (hk : oddCount K n < 64497107) :
    ReachesOne n :=
  Collatz.Cycle40.reachesOne_of_blocks_le_13421 CollatzBig.Big40.descends_below hn hK hper hm hk

end CollatzBig.Cycle40
