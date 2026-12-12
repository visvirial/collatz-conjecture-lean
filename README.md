# collatz-conjecture-lean

[![Lean Action CI](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/lean_action_ci.yml)
[![CollatzBig (full re-verification)](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/big.yml/badge.svg)](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/big.yml)
[![Applegate-Lagarias kernel search](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/al.yml/badge.svg)](https://github.com/visvirial/collatz-conjecture-lean/actions/workflows/al.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25110968.svg)](https://doi.org/10.5281/zenodo.25110968)

A Lean 4 + Mathlib formalization of partial results on the Collatz (3x+1) conjecture.

**The conjecture itself is not proved.** `Collatz.Conjecture` is stated as a `Prop`. The library
proves reductions, density theorems, cycle constraints, kernel-checked verifications and the
2-adic theory of the map. There is no `sorry`, no `native_decide`, and every declaration depends
only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (checked by `lake test`
for the `Collatz` library and by `#guard_msgs` audits for `CollatzBig`).

Highlight: the Applegate–Lagarias lower bound for total stopping times, with their constant
`γ = 1/(log 2 - (14/29) log 3) ≈ 6.14316` (Math. Comp. 2003, Thm 1.1), is proved by running their tree
search in the Lean kernel (`Collatz.LSA.long_stopping_AL_14_29` and the paper form `long_stopping_AL_14_29_paper_num`,
`σ_T(n) > 6.14316 log n` for infinitely many `n`; about `10^11` kernel steps, checked in one
GitHub Actions run of 2 h 27 min with checker 4; see [Integers reaching 1 and long trajectories](#integers-reaching-1-and-long-trajectories)).
The same pipeline goes beyond their constant with the ratio `15/31`: `long_stopping_AL_15_31_paper_num`
gives infinitely many `n` with `σ_T(n) > 6.18962 log n` (`γ(15/31) ≈ 6.18963`), and the ratio `31/64`,
checked entirely on GitHub Actions, gives `σ_T(n) > 6.21091 log n` (`long_stopping_AL_31_64_paper_num`);
`20/41` gives `σ_T(n) > 6.35975 log n` (`long_stopping_AL_20_41_paper_num`, one GitHub Actions run
of 3 h 17 min), `22/45` gives `σ_T(n) > 6.40829 log n` (`long_stopping_AL_22_45_paper_num`, one
run of 6 h 53 min, 76 runner-hours), `24/49` gives `σ_T(n) > 6.44947 log n`
(`long_stopping_AL_24_49_paper_num`, one run of 15 h 53 min, 203 runner-hours), and `26/53` gives
`σ_T(n) > 6.48486 log n` (`long_stopping_AL_26_53_paper_num`, 31.6 million leaves, 415
runner-hours of chunk jobs; the claim check, which ran out of time on the runner, was completed
locally with the same commit and artifacts). The largest, the ratio `1/2`, reaches the
random-walk constant `γ₀ = 2/log(4/3) ≈ 6.95212` itself: `long_stopping_AL_1_2_paper_num` gives
infinitely many `n` with `σ_T(n) > (2/log(4/3)) log n` (`≥ 6.95211 log n`) and
`σ(n) > (3/log(4/3)) log n` (`≥ 10.42817 log n`), Amano's `σ∞(n) ≥ 6.9521 ln n` (2021) checked by
the kernel (checker 5, module form; 30.8 million leaves, 134 512 chunk modules, two GitHub Actions
runs with 256 chunk jobs, 386.9 + 378.9 = 765.8 runner-hours of chunk jobs).

Notation: `step n = n/2` or `3n+1`; the accelerated map `T n = kstepT n = n/2` or `(3n+1)/2`;
`s_j(n)` (`oddCount j n`) is the number of odd values among `n, T n, …, T^(j-1) n`.

## Results at a glance

| Result | Lean | Literature |
| --- | --- | --- |
| Every `2 ≤ n < 2^40` (`= 1099511627776`) drops below itself, hence reaches 1 (compiled off CI; CI re-verifies `n < 7281311744 = 434·2^24`, `CollatzBig.Ext.descends_below`) | `CollatzBig.Big40.descends_below`, `reachesOne_below` | (verification) |
| A nontrivial cycle has length `≥ 27869189` (`≥ 17087915` in the accelerated convention); from `434·2^24`: `≥ 492531` (`≥ 301994`) | `CollatzBig.Big40.cycle_length_ge`, `kstepT_period_ge`; `CollatzBig.Ext.cycle_length_ge` | Eliahou 1993 (`17087915` elements of a `T`-cycle) |
| The only circuit (1-cycle) is `1 → 2 → 1`, without Baker's theorem | `Collatz.no_circuit` | Steiner 1978 (with Baker); Baker-free measure `\|S log 2 - K log 3\| ≥ 10^-1300 K^-600` formalized by EvanOman (`EvanOman/collatz-lean`, MIT, copied in `Collatz/ThirdParty/EvanOman/`) |
| No nontrivial circuit with fewer than `10^490` odd steps, with no analytic input and no verification hypothesis | `Collatz.no_circuit_lt_ten_pow_490` | Steiner 1978 (bounded form) |
| No nontrivial cycle with `≤ 117` odd blocks (Simons–de Weger: `≤ 68`) and fewer than `6586818670` odd steps (up to 13422 blocks with smaller bounds; from `434·2^24`: `≤ 89` blocks and fewer than `64497107`) | `CollatzBig.Cycle40.reachesOne_of_blocks_le_68`, `CollatzBig.Cycle40TwoAdic.reachesOne_of_blocks_le_117`; `CollatzBig.MCycleTwoAdic.reachesOne_of_blocks_le_89` | Simons–de Weger 2005 (bounded form) |
| Conjecture ⟺ descent in 64 of the 1024 classes mod `2^10` | `conjecture_iff_survivors_descend` | cf. Terras 1976 (classes mod `2^k`) |
| Almost every `n` drops below itself (density 0 of exceptions) | `almost_all_descend`, `density_not_descends` | Terras 1976, Everett 1977 |
| Exact density of stopping time `≤ k`, exponential tail `≈ 2^(-0.05k)` | `density_stopsBy`, `density_tail_le` | Terras 1976, Lagarias 1985 (Thm D) |
| Coefficient stopping time conjecture up to level `17087914` (from `434·2^24`: `301993`) | `CollatzBig.Big40.stopsBy_iff_goodSet`, `CollatzBig.Ext.stopsBy_iff_goodSet` | Terras 1976 |
| Almost every `n` gets below `n^c` for every `c > log 3 / log 4` | `korec` | Korec 1994 |
| At least `κ N^0.4848` integers `≤ N` reach 1 | `card_reachesOne_ge_rpow_krasikov` | Crandall 1978, Krasikov 1989 (method) |
| At least `κ N^0.8417` integers `≤ N` reach 1 | `card_reachesOne_ge_rpow_krasikov1` | Krasikov–Lagarias 2003 (exponent 0.84) |
| At least `κ N^0.8531` integers `≤ N` reach 1 | `card_reachesOne_ge_rpow_krasikov1_h11` | Krasikov–Lagarias 2003 (method at their `k = 12`; their Table 2 stops at `k = 11`, 0.8418) |
| At least `κ N^0.8724` integers `≤ N` reach 1 | `card_reachesOne_ge_rpow_kl14` | Krasikov–Lagarias 2003 (difference inequalities at their `k = 14`) |
| … `κ N^0.8812` (separate library `CollatzKL`, not built by default) | `card_reachesOne_ge_rpow_kl15` | Krasikov–Lagarias 2003 (their `k = 15`) |
| … `κ N^0.8892` (level 16) and `κ N^0.903` (level 18), checked on GitHub Actions only (`kl.yml`; the generated certificates are not committed) | `card_reachesOne_ge_rpow_kl16`, `card_reachesOne_ge_rpow_kl18`, proving `KLClaims.kl16_2223_2500`, `KLClaims.kl18_903_1000` | Krasikov–Lagarias 2003 (their `k = 16`, `18`); Mazur 2026 (`0.90` at level 18, `native_decide`) |
| For every `t > 0` with `3 ∤ t`: at least `κ_t N^0.8724` integers `≤ N` have an orbit through `t` (`N ≥ N_t`; under `step` and under the accelerated map `kstepT`) | `card_reaches_ge_rpow_kl14`, `card_reachesT_ge_rpow_kl14` | Krasikov–Lagarias 2003; Mazur 2026 (any target `t`, `3 ∤ t`) |
| … `κ_t N^0.8812` (library `CollatzKL`) | `card_reaches_ge_rpow_kl15`, `card_reachesT_ge_rpow_kl15` | as above |
| Reaching 1 under a generalized Collatz map `n ↦ a_i n` (`n ≡ i mod p`) is undecidable | `Conway.exists_genCollatz_undecidable`, `Conway.genCollatz_reach_one_undecidable` | Conway 1972 |
| Infinitely many `n` need `≥ 5.78 log n - c` steps to reach 1 | `long_stopping_log_fifteen` | Applegate–Lagarias 2003 (method) |
| … `≥ 5.82 log n - c` steps, by the Applegate–Lagarias tree search run in the kernel (GitHub Actions) | `Collatz.LSA.long_stopping_AL_28_59` | Applegate–Lagarias 2003 |
| … `≥ 6.14316 log n - c` steps: the Applegate–Lagarias constant itself (ratio 14/29, same pipeline) | `Collatz.LSA.long_stopping_AL_14_29`, `long_stopping_AL_14_29_paper`, `long_stopping_AL_14_29_paper_num` | Applegate–Lagarias 2003 (Thm 1.1) |
| Beyond Applegate–Lagarias (ratio 15/31; checker 4, entirely on GitHub Actions; earlier checker 3 with a local assembly): infinitely many `n` with `σ_T(n) > 6.18962 log n` and `σ(n) > 9.18460 log n` | `Collatz.LSA.long_stopping_AL_15_31`, `long_stopping_AL_15_31_paper`, `long_stopping_AL_15_31_paper_num` | extends Applegate–Lagarias 2003 |
| Beyond Applegate–Lagarias (ratio 31/64, checker 4, entirely on GitHub Actions): infinitely many `n` with `σ_T(n) > 6.21091 log n` and `σ(n) > 9.21932 log n` | `Collatz.LSA.long_stopping_AL_31_64`, `long_stopping_AL_31_64_paper`, `long_stopping_AL_31_64_paper_num` | extends Applegate–Lagarias 2003 |
| Beyond Applegate–Lagarias (ratio 20/41, checker 4, entirely on GitHub Actions): infinitely many `n` with `σ_T(n) > 6.35975 log n` and `σ(n) > 9.46207 log n` | `Collatz.LSA.long_stopping_AL_20_41`, `long_stopping_AL_20_41_paper`, `long_stopping_AL_20_41_paper_num` | extends Applegate–Lagarias 2003 |
| Beyond Applegate–Lagarias (ratio 22/45, checker 4, entirely on GitHub Actions): infinitely many `n` with `σ_T(n) > 6.40829 log n` and `σ(n) > 9.54123 log n` | `Collatz.LSA.long_stopping_AL_22_45`, `long_stopping_AL_22_45_paper`, `long_stopping_AL_22_45_paper_num` | extends Applegate–Lagarias 2003 |
| Beyond Applegate–Lagarias (ratio 24/49, checker 4, entirely on GitHub Actions): infinitely many `n` with `σ_T(n) > 6.44947 log n` and `σ(n) > 9.60840 log n` | `Collatz.LSA.long_stopping_AL_24_49`, `long_stopping_AL_24_49_paper`, `long_stopping_AL_24_49_paper_num` | extends Applegate–Lagarias 2003 |
| Beyond Applegate–Lagarias (ratio 26/53, checker 4; chunks, assembly and `Final` on GitHub Actions, the claim check locally): infinitely many `n` with `σ_T(n) > 6.48486 log n` and `σ(n) > 9.66611 log n` | `Collatz.LSA.long_stopping_AL_26_53`, `long_stopping_AL_26_53_paper`, `long_stopping_AL_26_53_paper_num` | extends Applegate–Lagarias 2003 |
| Ratio 1/2, the random-walk constant (checker 5, module form, entirely on GitHub Actions): infinitely many `n` with `σ_T(n) > (2/log(4/3)) log n` and `σ(n) > (3/log(4/3)) log n` (`2/log(4/3) ≥ 6.95211`, `3/log(4/3) ≥ 10.42817`) | `Collatz.LSA.long_stopping_AL_1_2`, `long_stopping_AL_1_2_paper`, `long_stopping_AL_1_2_paper_num` (from `al_paper_1_2`, `alGamma_1_2_ge`, `alGammaC_1_2_ge`) | Amano 2021 (`σ∞(n) ≥ 6.9521 ln n`) |
| Paper form, no additive constant: a `P/Q` covering gives infinitely many `n` with `σ_T(n) > γ log n` (`T`-steps, as in the paper) and `σ(n) > γ_C log n` (standard steps, `γ_C = (P+Q)/(Q log 2 - P log 3)`); for `14/29`: `σ_T(n) > 6.14316 log n`, `σ(n) > 9.10882 log n` | `Collatz.LSA.al_paper`, `al_paper_14_29` (applied to the covering in every generated `Final` module with `2P ≤ Q` as `long_stopping_AL_<P>_<Q>_paper`) | Applegate–Lagarias 2003 (Thm 1.1, as stated) |
| Finitely many paradoxical sequences would imply the conjecture | `RozierTerracol.conjecture_of_finite_paradoxical` | Rozier–Terracol 2025 (Cor. 3.3) |
| Syracuse valuation vectors: affine formula, uniqueness, exact geometric law; `Syrac(ℤ/3^k)` and its compatibility | `TaoSyracuse.affine`, `prob_syrVec_eq`, `Syrac_compat` | Tao 2022 (§1, Lemma 6.2) |
| Conjecture ⟺ conjecture on one arithmetic progression `{a + d n}`; same reduction for divergent orbits and cycles | `MonksAP.conjecture_iff_arith_prog`, `exists_unbounded_of_unbounded`, `exists_reaches_cycle` | K. M. Monks 2006 |
| Optimal cycle-minimum criterion: a `T`-cycle of length `l` with `k` odd steps has an element `x` with `(2^l - 3^k) x ≤ M_{l,k} = ∑ 3^(k-1-i) 2^⌊il/k⌋`, and `M_{l,k} = max_s min_rot φ` is attained by the Christoffel word | `HH.exists_le_hhM`, `HH.isGreatest_min_rotate`, `HH.le_hhM_log` | Halbeisen–Hungerbühler 1997 |
| The 3x+1 semigroup generated by `2` and `(2k+1)/(3k+2)` is `{a/b > 0 : 3 ∤ b}`; in particular it contains every positive integer (weak conjecture) | `ALSemigroup.mem_S3_iff`, `weak_conjecture`, `wild_numbers` | Applegate–Lagarias 2006 |
| Explicit series for `Q⁻¹`; conjecture ⟺ `ℤ⁺ ⊆ Q⁻¹(⅓ℤ)` | `TwoAdic.bernstein_formula`, `conjecture_iff_bernstein` | Bernstein 1994 |
| The autoconjugacy `Ω`; the solenoidal maps commuting with `T` are exactly `id`, `Ω`, `0`, `-1` | `TwoAdic.T_Ω`, `solenoidal_commute_iff` | Monks–Yazinski 2004 |
| `T` on `ℤ₂` is conjugate to the shift by an isometric bijection `Q` | `TwoAdic.Qequiv`, `Qequiv_conj` | Lagarias 1985 (Thm L), Bernstein–Lagarias 1996 |
| `ℤ₂` has exactly `2^p` points of period dividing `p`, all rational | `TwoAdic.card_periodic`, `periodic_rational` | cf. Lagarias 1985, Bernstein 1994 |
| `T` preserves Haar measure, is exact, strongly mixing and Bernoulli | `T_measurePreserving`, `T_exact`, `T_mixing`, `paritySeq_measurePreserving` | Matthews–Watts 1984, Lagarias 1985 (Thms K, L), Bernstein–Lagarias 1996 |
| Law of large numbers, central limit theorem and equidistribution mod `2^k` for 2-adic orbits | `odd_fraction_ae`, `oddCount2_clt`, `orbit_equidistributed_mod` | equidistribution: Matthews–Watts 1984, Lagarias 1985 (Thm K); LLN and CLT follow from the Bernoulli property |
| Conjecture ⟺ `3 Q(n) ∈ ℤ` for every `n ≥ 1` | `TwoAdic.conjecture_iff_three_mul_Q` | Lagarias 1985 (third form); Bernstein 1994 (via an explicit `Q⁻¹`) |

A longer write-up (methods, engineering notes, references) is in [`docs/overview.md`](docs/overview.md).

The `CollatzBig.*` results up to `434·2^24` rest on 10267 kernel-checked chunk theorems and two
certificate modules; see [`CollatzBig/PROVENANCE.md`](CollatzBig/PROVENANCE.md) for the clean
rebuild from `git archive`, and `.github/workflows/big.yml` for a re-verification of all of them
from source on GitHub Actions. The verification up to `2^40` (`CollatzBig.Big40`, `Cycle40`,
`Cycle40TwoAdic`) adds 1299 chunk modules (662899 kernel-checked declarations) on top of the `2^32`
base; it is not part of CI: its 7311 chunk modules were compiled from `git archive` of commit
`37c8893` on rented servers (1381 CPU-hours) and assembled, audited and replayed with `leanchecker`
locally (`CollatzBig/PROVENANCE.md`).

## Building and checking

```sh
lake exe cache get
lake build      # the Collatz library (CI)
lake test       # CollatzTest: axiom audit of every Collatz.* declaration, and the main statements
lake build CollatzKL   # optional: the Krasikov–Lagarias certificate at level 15 (1 CPU-hour)
```

`CollatzTest/Axioms.lean` fails the build if any `Collatz.*` declaration uses an axiom other than
`propext`, `Classical.choice`, `Quot.sound`; `CollatzTest/Statements.lean` restates the main
`Collatz.*` theorems (the `CollatzBig` ones are outside the Lake build). Both run in CI.

The large verifications (`CollatzBig/`) are not a Lake target, because `lake build` would recompile
every chunk (about 4.5 GB of memory and 40 s each). They are compiled with `lean -o` and assembled
by scripts; `CollatzBig/Audit.lean`, `ExtAudit.lean`, `CircuitAudit.lean`, `MCycleAudit.lean`,
`MCycleTwoAdicAudit.lean`, `Big40Audit.lean`, `Cycle40Audit.lean` and `Cycle40TwoAdicAudit.lean`
check their axioms with `#guard_msgs`. See [Large verification](#large-verification-collatzbig).

## Results in detail

### Reduction and residue certificates

```lean
theorem conjecture_iff_survivors_descend :
    Conjecture ↔ ∀ n, 2 ^ 10 ≤ n → n % 2 ^ 10 ∈ survivors 10 → Descends n
theorem survivors_ten_length : (survivors 10).length = 64
```

`cert k r` tracks the orbit of `2^k m + r` as an affine form in `m`; a class is certified once the
coefficient drops below `2^k` (`Collatz/Residue.lean`). The survivor counts for `k = 0..16` agree
with OEIS A076227 (checked numerically; only `k = 10` is a theorem).

### Cycles

For a cycle with `a` even and `b` odd steps (orbit `xᵢ`), `2^a ∏ xᵢ = ∏ (3xᵢ + 1)` over the odd
`xᵢ`, so `3^b < 2^a` and `m^b 2^a ≤ (3m+1)^b` when all odd elements are `≥ m`
(`Collatz/Cycle.lean`). With the verification below `1024`, a direct exponent check gives cycle
length `≥ 106` (`noCycleExponents_1024`). `cycCheck2` (`Collatz/CycleBound.lean`) refutes the
inequalities with the convergents `176251/111202 < log₂ 3 < 301994/190537` and small integers only;
with `7281311744` it gives length `≥ 492531` (odd `≥ 190537`, even `≥ 301994`), the most these
convergents can give. `cycCheck3` (`Collatz/Big40Defs.lean`) uses the next convergents
`16785921/10590737 < log₂ 3 < 17087915/10781274`; with a verified range `N > 9.85·10^11` it gives
odd `≥ 10781274`, even `≥ 17087915` (Eliahou's bound) and length `≥ 27869189`. With the
verification up to `2^40` (`CollatzBig.Big40` below) this is a theorem:

```lean
theorem CollatzBig.Big40.reachesOne_below : ∀ n, 1 ≤ n → n < 1099511627776 → ReachesOne n
theorem CollatzBig.Big40.cycle_length_ge {n p : ℕ} (hc : IsCycle n p) (hnr : ¬ ReachesOne n) :
    27869189 ≤ p
theorem CollatzBig.Big40.kstepT_period_ge {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (h : kstepT^[p] n = n) (hnr : ¬ ReachesOne n) : 17087915 ≤ p
```

A positive integer periodic point of the 2-adic map with period `p` that does not reach 1 is a Collatz cycle with exactly `p`
even steps (`Collatz/NatCycles.lean`: `card_evens_kstepT`), so `p ≥ 65`, `p ≥ 301994` from
`434·2^24`, and `p ≥ 17087915` from `2^40` (`CollatzBig.Big40.natCast_periodic_ge`).

A circuit (`k` odd steps, then `l` even steps, back to `n`) satisfies
`2^(k+l) n + 2^k = 3^k n + 3^k`, so `(k+l)/k` approximates `log₂ 3` within `1/(k n ln 2)`. With
`n ≥ 7281311744` and the adjacent Farey fractions
`9809721694/6189245291 < log₂ 3 < 630138897/397573379` (from kernel certificates with numerals of
up to 630 million bits in `CollatzBig/CircuitCert.lean`, combined in `CollatzBig/Circuit.lean`), every circuit with `k < 6586818670` is the
trivial one (`Collatz/Circuit.lean`, `CollatzBig/Circuit.lean`):

```lean
theorem CollatzBig.Circuit.no_circuit {n k l : ℕ} (hc : IsCircuit n k l) (hk : k < 6586818670) :
    n = 1 ∧ k = 1 ∧ l = 1
```

From `n < 2^40` the same argument, with the integrality check replaced by the 2-adic bound below
and the certificates of `Collatz/Log23Chain.lean`, gives `k < 3149971404836`
(`CollatzBig.Cycle40.no_circuit`). Both are superseded for circuits by the unconditional theorems
below.

The verified range is in fact not needed: a circuit with `k` odd steps starts at
`n ≡ -1 (mod 2^k)` (`IsCircuit.two_pow_dvd`), so `n ≥ 2^k - 1`. Circuits with `k < 1636` are
excluded by the verification of `n < 1024` (`no_circuit_lt_1636`). (The congruence is classical:
Davison 1977 writes a circuit start as `2^k h - 1`, and Simons–de Weger 2005, §1.4, and Hercher 2023,
Lemma 8, state `n ≥ 2^k - 1`; other Lean repositories formalize the same argument with smaller
bounds, and one proves the full Steiner theorem without Baker (its measure is used below), see `docs/report/report.tex`,
"Circuits and m-cycles without Baker's theorem". What is new here is only the size of the kernel-checked
certificate.) For `k ≥ 1636` the size bound
`n ≥ 2^1636 - 1` is enough for every Farey pair of convergents up to about `10^491`
(`circuit_k_ge_of_farey_two_pow`). With the consecutive convergents `a/b`, `c/d` of `log₂ 3` with
`b + d ≥ 10^490` (certificates `2^a < 3^b` and `(M + 1) 3^d ≤ M 2^c` multiplied along the continued
fraction with denominator `2^3320` in `Collatz/Log23Conv.lean`, generated by
`scripts/log23_conv.py`; no large power is evaluated), `Collatz/CircuitTwoAdic.lean` proves,
unconditionally and inside the `Collatz` target:

```lean
theorem Collatz.no_circuit_lt_ten_pow_490 {n k l : ℕ} (hc : IsCircuit n k l) (hk : k < 10 ^ 490) :
    n = 1 ∧ k = 1 ∧ l = 1
```

**Steiner's theorem.** The remaining circuits are excluded with an effective irrationality measure
instead of a longer chain. `Collatz/ThirdParty/EvanOman/TwoLogBound.lean` is copied from
[`EvanOman/collatz-lean`](https://github.com/EvanOman/collatz-lean) (commit `e7f1b6d`, file
`Collatz/Theory/EffectiveIrrationality.lean`, by EvanOman, MIT license, see
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md)): only the 809 lines that its bound needs, proofs
unchanged, namespace renamed to `Collatz.ThirdParty.EvanOman`. It proves without Baker's theorem
(signed moments of an explicit kernel, a determinant criterion)

```lean
theorem Collatz.ThirdParty.EvanOman.two_log_power_bound (S K : ℕ) (hK : 0 < K) :
    1 / ((10:ℝ)^1300 * (K:ℝ)^600) ≤ |(S:ℝ) * Real.log 2 - K * Real.log 3|
```

With `D = 2^(k+l) - 3^k` the circuit equation gives `n D < 3^k` and
`0 < (k+l) log 2 - k log 3 ≤ D / 3^k`, so `n < 10^1300 k^600` (`IsCircuit.lt_ten_pow_mul`); with
`n ≥ 2^k - 1` this forces `k < 2^20` (`ten_pow_mul_lt_two_pow`), and the bounded form above
finishes. `Collatz/CircuitFull.lean` (in the `Collatz` target; both modules compile in about 36 s
on one thread):

```lean
theorem Collatz.no_circuit {n k l : ℕ} (hc : IsCircuit n k l) : n = 1 ∧ k = 1 ∧ l = 1
theorem Collatz.reachesOne_of_isCircuit {n k l : ℕ} (hc : IsCircuit n k l) : ReachesOne n
```

The Baker-free analytic input is EvanOman's; `EvanOman/collatz-lean` also states the full theorem
for its own formulation of the map (`steiner_one_circuit_unconditional`).

More generally (`Collatz/MCycle.lean`, `CollatzBig/MCycle.lean`), a `T`-cycle of length `K` with
`k` odd steps, `m` odd blocks and all elements `≥ N` satisfies `N^m 2^K ≤ (N+1)^m 3^k` (only block
starts contribute), so `0 < K ln 2 - k ln 3 ≤ m ln(1 + 1/N)`. One Farey pair per range of `m` then
excludes all lattice points (`scripts/mcycle_cert.py`, certificates in `CollatzBig/MCycleCert.lean`
and `CircuitCert.lean`):

| odd blocks `m ≤` | 13 | 38 | 63 | 68 | 88 | 469 |
| --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with odd steps `<` | 397573379 | 171928773 | 118212940 | 64497107 | 64497107 | 10781274 |

From `n < 2^40` (`Collatz/Cycle40.lean`, `CollatzBig/Cycle40.lean`; no large numerals, the
certificates are the chained bounds of `Collatz/Log23Chain.lean`, parameters from
`scripts/log23_chain.py --params`):

| odd blocks `m ≤` | 6 | 11 | 68 | 116 | 1967 | 5785 | 9603 | 13421 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with odd steps `<` | 137528045312 | 72057431991 | 6586818670 | 6586818670 | 397573379 | 171928773 | 118212940 | 64497107 |

Every nontrivial cycle has at least `10781274` odd steps anyway (`CollatzBig.Big40.odds_card_ge`),
so beyond `m = 13421` (`13422` below) the method adds nothing.

```lean
theorem CollatzBig.MCycle.reachesOne_of_blocks_le_68 (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 68) (hk : oddCount K n < 64497107) : ReachesOne n
theorem CollatzBig.Cycle40.reachesOne_of_blocks_le_68 (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hper : kstepT^[K] n = n) (hm : oddBlocks K n ≤ 68) (hk : oddCount K n < 6586818670) : ReachesOne n
```

(Simons and de Weger excluded all `m ≤ 68` with Baker's theorem; for `m = 1` the integrality of
the circuit equation gives the larger bound above, which does not carry over to `m ≥ 2`.)

The 2-adic fact behind the unconditional circuit bound also helps for `m ≥ 2`, but only by one
block (`Collatz/MCycleTwoAdic.lean`). Write `s_j` for the block starts and `e_j` for the even
element after each odd run; then `2^K / 3^k = ∏ (1 + 1/s_j) / (1 + 1/e_j)` (so only the block starts
need to be large, not the minimum of the cycle), and since `2 (T y + 1) = 3 (y + 1)` for odd `y`,
`2^k ∏ (e_j + 1) = 3^k ∏ (s_j + 1)`, hence `2^k ∣ ∏ (s_j + 1)`. With all `s_j ≥ N` the product
`∏ (1 + 1/s_j)` is largest when `m - 1` of them equal `N`, which gives
`N^(m-1) 2^K (2^k - (N + 1)^(m-1)) ≤ (N + 1)^(m-1) 3^k 2^k` (`mcycle_size_two_adic`): for large `k`,
`(1 + 1/N)^m` becomes `(1 + 1/N)^(m-1)`. A block of length 1 can still start near `N`, so nothing
more is gained, and without a verified range nothing at all for `m ≥ 2`. Every row of the tables
extends by one block (`CollatzBig/MCycleTwoAdic.lean`, `Collatz/Cycle40TwoAdic.lean`,
`CollatzBig/Cycle40TwoAdic.lean`):

| verified range | odd blocks `m ≤` (was) → no nontrivial cycle with odd steps `<` |
| --- | --- |
| `n < 1024` (`Collatz` target) | `2` (`1`) → 1636; `4` (`3`) → 306; `6` (`5`) → 253; `8` (`7`) → 200 |
| `n < 7281311744` | `14` (`13`) → 397573379; `39` (`38`) → 171928773; `64` (`63`) → 118212940; `89` (`88`) → 64497107; `470` (`469`) → 10781274 |
| `n < 2^40` (`CollatzBig.Cycle40TwoAdic`) | `7` (`6`) → 137528045312; `12` (`11`) → 72057431991; `117` (`116`) → 6586818670; `1968` (`1967`) → 397573379; `5786`, `9604`, `13422` (`5785`, `9603`, `13421`) → 171928773, 118212940, 64497107 |

### Density and stopping times

```lean
-- Terras: parity vectors of length k correspond to residues mod 2^k
theorem parity_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => fun i : Fin k => decide (kstepT^[i] r % 2 = 1))
-- the exceptions to descent have density 0
theorem density_not_descends :
    Tendsto (fun N => #{n < N | ¬ Descends n} / N) atTop (𝓝 0)
-- exact density of stopping time ≤ k, and its exponential tail
theorem density_stopsBy (k : ℕ) :
    Tendsto (fun N => #{n < N | ∃ j ∈ Icc 1 k, kstepT^[j] n < n} / N) atTop (𝓝 (#(goodSet k) / 2 ^ k))
theorem density_tail_le (k : ℕ) :
    1 - #(goodSet k) / 2 ^ k ≤ Real.exp (-((Real.log 2 - Real.binEntropy theta) * k))
theorem goodSet_card_hundred : #(goodSet 100) = 2 ^ 100 - 302560669500543257546172187
-- Korec: almost every n gets below n^c
theorem korec {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) (q : ℕ) : ∃ N0, ∀ N ≥ N0,
    q * #{n < N | ∀ j, n ^ c ≤ step^[j] n} ≤ N
```

- Terras (`Collatz/Terras.lean`): residues are counted by their number of odd steps
  (`∑ a^s b^(k-s) = (a+b)^k`); a class with `3^s < 2^k` descends for all `n ≥ 8^k`.
- Korec (`Collatz/Korec.lean`): for `2^t ≤ n < 2^(t+1)`, `T^t n < 2·3^s + (3/2)^t`, and the second
  moment `∑_r (2 s(r) - t)^2 = t 2^t` controls `s`.
- `Collatz/StoppingTime.lean`: stopping time and coefficient stopping time agree for `n ≥ 3^k`.
- `Collatz/StoppingDist.lean`: `#goodSet k` for every `k` by a recursion over `s`, evaluated in
  the kernel.
- `Collatz/TerrasD.lean`: weighting residues by `θ^s (1-θ)^(k-s)` with `θ = log 2 / log 3` gives
  `#badSet k ≤ exp (k H(θ))`, where `H(θ) / log 2 ≈ 0.94996` (Lagarias 1985, Theorem D).
- Coefficient stopping time conjecture (`Collatz/CoeffStop.lean`, `CollatzBig/CoeffStop.lean`,
  `CollatzBig/Ext.lean`, `CollatzBig/Big40.lean`): if `n` has not dropped below itself in `j` steps then
  `2^j n^s ≤ (3n+1)^s`, which the cycle check refutes for large `n`. Below the verified range the
  verification bounds the stopping time by `1000`; `n < 2^17` is checked directly. Hence, for
  `k < 301994` (`k < 17087915` with `CollatzBig.Big40.stopsBy_iff_goodSet`), the `n ≥ 2` with
  stopping time `≤ k` are exactly the classes of `goodSet k`.

### Integers reaching 1 and long trajectories

```lean
theorem card_reachesOne_ge_rpow (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (Real.log 2 / Real.log 86) ≤ 2 * #{n ≤ N | ReachesOne n}
theorem card_reachesOne_ge_rpow_krasikov : ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 5 ≤ N →
    κ * (N : ℝ) ^ ((303 : ℝ) / 625) ≤ #{n ≤ N | ReachesOne n}
theorem long_stopping_log_fifteen (L : ℕ) : ∃ n, 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧ (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    19 * Real.log n - 145 * Real.log 3 ≤ (19 * Real.log 2 - 9 * Real.log 3) * (L + 2 : ℕ)
```

- `Collatz/Crandall.lean`: the backward tree from `1` branches at every node (two exponents
  `3 ≤ a ≤ 8` per residue mod `9`).
- `Collatz/Krasikov.lean`: all exponents `2 ≤ a ≤ 30`, constants for the residues mod `27`, and the
  step inequality for every residue mod `81` checked by `decide +kernel`
  (`scripts/krasikov_cert.py`): Krasikov's exponent `3/7` (`card_reachesOne_ge_three_sevenths`).
- `Collatz/KrasikovGen.lean`: the same argument with the modulus, exponent and weights as parameters;
  with constants for the residues mod `3^9` (packed into one natural number) and integer weights
  certified by `W_a^625 2^(303a) ≤ 3^303 2^(40·625)`, the exponent is `303/625 = 0.4848`
  (`scripts/krasikov_gen_cert.py`; moduli `3^3 … 3^9` give `0.436 … 0.485`). Krasikov–Lagarias
  reached `0.84` with a different system of difference inequalities.
- `Collatz/KrasikovGen1.lean`: also the child `(2m - 1)/3 < m` with its full weight `(3/2)^γ`, by
  induction on `#backTree m x` (a child's cut tree misses its parent); with constants mod `3^10`
  (`scripts/krasikov_gen1_cert.py`, 177147 inequalities in 81 kernel pieces, about 3 minutes) the
  exponent is `8417/10000 = 0.8417` (`card_reachesOne_ge_rpow_krasikov1`). Moduli `3^3 … 3^10`
  give `0.689 … 0.842`, the values of Krasikov–Lagarias' Table 2 (their `k` is `h + 1`).
- `Collatz/KrasikovGen1H11.lean`: the same mod `3^11`, exponent `8531/10000 = 0.8531`
  (`card_reachesOne_ge_rpow_krasikov1_h11`), beyond the range of Krasikov–Lagarias' Table 2
  (`k ≤ 11`, best `0.8418`). Not a new record: the unrefereed repository `msharpe248/collatz` lists
  the same optimum for `k = 12` and proves larger exponents in Lean (up to `0.8676` at `k = 14`; we
  rebuilt it and replayed it with leanchecker, see below); see `docs/report/report.tex`,
  "Comparison with the literature". The constants
  (24 bits) are in 243 blocks found through a binary tree of definitions, so that a kernel lookup
  shifts one block instead of the whole table (`Collatz/K1H11/Table.lean`); the 531441 inequalities
  are checked in 81 pieces over the 9 generated modules `Collatz/K1H11/P*.lean`
  (`scripts/krasikov_gen1_split.py`, about 1.5 minutes and 8.2 GB each, 14 CPU-minutes in all).
- `Collatz/KrasikovKL.lean`: Krasikov–Lagarias' own system of difference inequalities (2003; the
  "no truncation" form `L^NT_k`), proved sound once for any level, exponent `u/v` and integer
  certificate. Weights `W i` live on the `3^(k-1)` residues `m = 3i + 2` mod `3^k`; every row has at
  most two terms: `Q W_i ≤ A W_(4i+2 mod 3^(k-1))`, plus `B1 aux` (for `m ≡ 2 mod 9`) or `B3 aux`
  (for `m ≡ 8 mod 9`), where `aux` is the least of the three lifts of the child's index and
  `A/Q ≤ 4^(-u/v)`, `B1/Q ≤ (3/4)^(u/v)`, `B3/Q ≤ (3/2)^(u/v)` are checked as integer
  inequalities. The proof is a strong induction on the number of predecessors under `step`: the
  predecessor sets of `4a` and of `(2a - 1)/3` (or `2(2a - 1)/3`) are disjoint subsets of that of
  `a` that miss `a`, so no elimination of advanced terms is needed. Starting from `a = 5`
  (`card_reachesOne_ge_kl`). The rows are checked by `klRow` in the Mathlib-free
  `Collatz/KLDefs.lean`: weights in blocks of 729 found through a binary tree of definitions.
  Mazur (2026) used the same system at level 18 in Lean, with the certificates checked by
  `native_decide`; here everything is checked by `decide +kernel`.
  `scripts/krasikov_kl.py` finds the weights by power iteration, checks every row exactly and writes
  the modules.
- `Collatz/KrasikovKLTarget.lean`: the same certificates for an arbitrary target `t > 0` with
  `3 ∤ t` (`card_reaches_ge_kl` for `step`, `card_reachesT_ge_kl` for the accelerated map
  `kstepT`, the map of Krasikov–Lagarias and Mazur). The induction starts from a node `2^s t` that
  is `≡ 2 (mod 3)`, not periodic, and `≡ 5` modulo `3^k`, so that it has the (positive) weight of
  `5`; the last condition uses that `4` has order `3^(k-1)` modulo `3^k`. If `t` lies on a cycle
  (`{1, 2, 4}` or any other), its orbit is bounded by some `B` and `2^B t` is not periodic, so no
  cycle has to be excluded. A `step`-orbit through a node `≡ 2 (mod 3)` is also a `kstepT`-orbit
  through it.
- `Collatz/KrasikovKL14.lean`: level 14 (1594323 rows, `Collatz/KL14/`, 243 pieces in 9 modules,
  about 2–5 minutes and 1.1 GB each, about 30 CPU-minutes in all), exponent `2181/2500 = 0.8724`
  (`card_reachesOne_ge_rpow_kl14`; for an arbitrary target `t`, `3 ∤ t`:
  `card_reaches_ge_rpow_kl14`, `card_reachesT_ge_rpow_kl14`); the optimum of the level is about `0.87245`.
- `CollatzKL/KrasikovKL15.lean` (separate Lake library `CollatzKL`, not a default target:
  `lake build CollatzKL`): level 15 (4782969 rows, 729 pieces in 9 modules), exponent
  `2203/2500 = 0.8812` (`card_reachesOne_ge_rpow_kl15`; any target: `card_reaches_ge_rpow_kl15`,
  `card_reachesT_ge_rpow_kl15`); the optimum of the level is about `0.88125`.
  The weight table (38 MB of source) takes about 2 minutes and 1.7 GB; each of the 9 check modules
  (81 pieces, 531441 rows) about 6.5 minutes and 1.2 GB, about 1 CPU-hour in all.
  The unrefereed repository `msharpe248/collatz` proves `0.8676` at `k = 14`
  (`Collatz.K14.density_bound`, on the grid `x = 80000·2^y`); we rebuilt it from source at commit
  `ec8174b` and replayed its modules with leanchecker (December 2026): it uses only `propext`,
  `Classical.choice`, `Quot.sound`. Mazur's `0.90` (level 18) rests on `native_decide`.
- Higher levels (`.github/workflows/kl.yml`, run on demand; nothing generated is committed): the
  workflow regenerates the certificate (`scripts/krasikov_kl.py --big`, deterministic: the hashes of
  the generated files match a local run), checks the piece modules on several runners
  (`scripts/kl_build.sh`, plain `lean -o`, `decide +kernel`) and assembles
  `card_reachesOne_ge_rpow_kl<K>` with an axiom audit and a check against the hand-written statement
  in `Collatz/KLClaims.lean`. Level 16 (14348907 rows, 2187 pieces in 81 modules, 5 runner
  CPU-hours, about 1.25 ms per row): `2223/2500 = 0.8892` (`KLClaims.kl16_2223_2500`, optimum
  about `0.88927`), run 48503860307. Level 18 (129140163 rows, 19683 pieces in 729 modules):
  `903/1000 = 0.903` (`card_reachesOne_ge_rpow_kl18`, proving `KLClaims.kl18_903_1000`; optimum
  about `0.9032`), run 48551160272 at commit `358ccc8` (the `kl.yml` of `main`): 26 jobs, 1 h 52 min
  wall clock, 17.1 runner-hours; axioms `propext`, `Classical.choice`, `Quot.sound` only. Mazur's
  `0.90` at the same level uses `native_decide`.
- `Collatz/Conway/`: Conway's undecidability theorem. Halting of `Nat.Partrec.Code` (Mathlib's
  `ComputablePred.halting_problem`) is the search for a step bound `y` with `evaln y c 0 ≠ none`;
  the primitive recursive test is compiled (along `Nat.Primrec'`) into a counter-machine program with
  one unbounded search loop, and the machine is encoded FRACTRAN-style (prime exponents) as a
  generalized Collatz map `g n = a_(n mod p) n` whose orbit of the start value reaches `1` exactly when
  the code halts. `exists_genCollatz_undecidable` fixes one such map;
  `genCollatz_reach_one_undecidable` is the uniform form (map given by its coefficient list).
  Related: the Coq Library of Undecidability proves FRACTRAN halting undecidable, and the unrefereed
  Lean repository `moreisee/collatz-conjecture-lean` (November 2026, not checked by us) states a theorem
  of the same shape; this one was written independently.
- `Collatz/LongStop.lean`, `Collatz/LongStopGen.lean`: a potential on the residues mod `3^J`
  (`scripts/longstop_cert.py`) gives backward paths from `4` in which a proportion `≥ P/Q` of the steps
  are odd. Mod `3^5` with `P/Q = 2/5` gives `γ = 1/(log 2 - (2/5) log 3) ≈ 3.94` (`long_stopping_log`);
  mod `3^10` with `P/Q = 9/20` (a packed table of 59049 entries, checked by `decide +kernel` in 27
  pieces) gives `γ = 1/(log 2 - (9/20) log 3) ≈ 5.03` (trivially `1/log 2 ≈ 1.44`; Applegate–Lagarias
  reached `6.14` with about 350 million codewords, which `long_stopping_AL_14_29` below reproduces
  with their own method). `Collatz/LongStop12.lean` uses `3^12` with
  `P/Q = 6/13` (531441 entries in 81 packed pieces, `scripts/longstop_pot.c`, `scripts/gen_ls12.py`,
  checked in the 40 generated modules `Collatz/LS12/C*.lean`, about 5 CPU-minutes): `γ ≈ 5.38`.
  `Collatz/LongStop15.lean` uses `3^15` with `P/Q = 9/19`: `γ = 1/(log 2 - (9/19) log 3) ≈ 5.789`.
  A faster check (`Collatz/LSF/Basic.lean`, `Collatz/LongStopFast.lean`) visits each source residue
  once for its three lifts, only units, and splits the range into runs whose table lookups stay in
  one piece, so the piece is a literal the kernel evaluates once (guards make wrong run hints only
  fail); the 14348907 residues take about 10 CPU-minutes in 120 generated chunks
  (`Collatz/LS15/`, `scripts/longstop_pot_omp.c`, `scripts/gen_lsf.py 15 9 19 7 2187 40000`).
  The best ratios of this one-step potential grow slowly with the modulus (`3^16`: `21/44`,
  `γ ≈ 5.92`; `3^17`: `11/23`, `γ ≈ 5.96`; `scripts/longstop_value.c`).
- `Collatz/LongStopAL.lean`, `Collatz/LSA/Basic.lean`: the Applegate–Lagarias method itself. A
  ternary prefix tree of the `3`-adic unit classes is searched in the kernel: a class closes when
  some backward path of length `k` with `w` odd steps has `P k ≤ Q w`, otherwise it splits
  (`chunk_sound`, `covered_split`, `long_stopping_AL`). `scripts/al_vec.c` (`TREE` mode) finds the
  tree and per-chunk band hints (hints only steer the search; any hint is sound), and
  `scripts/gen_al.py` turns it into Mathlib-free chunk modules and assembly modules. For
  `P/Q = 28/59` (`data/al/tree-28-59.txt.xz`: 132636 leaves, about `4.3·10^9` kernel steps,
  2903 chunk modules) this gives `γ = 1/(log 2 - (28/59) log 3) ≈ 5.82` (`long_stopping_AL_28_59`),
  and for the paper's ratio `14/29` the paper's constant:

  ```lean
  theorem Collatz.LSA.long_stopping_AL_14_29 (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧
      kstepT^[L + 2] n = 1 ∧ (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
      (29 : ℕ) * Real.log n - 2 * (14 : ℕ) * Real.log 3 ≤
        ((29 : ℕ) * Real.log 2 - (14 : ℕ) * Real.log 3) * (L + 2 : ℕ)
  ```

  Like `CollatzBig`, the generated modules are not a Lake target: `.github/workflows/al.yml`
  regenerates them from the committed tree, checks the chunks on parallel runners (a check can be
  split over several runs) and assembles them with a `#guard_msgs` axiom audit. The 28/59 check
  took 101 jobs, 22.8 runner-hours (runs 46032421992, 46032440828, 46043134239).
  The paper's own ratio `14/29` (`γ = 1/(log 2 - (14/29) log 3) ≈ 6.14316`) is proved the same way as
  `Collatz.LSA.long_stopping_AL_14_29`: a tree with 3 016 916 leaves, 67 094 chunk modules and about
  `10^11` kernel steps, checked in 353 jobs (about 529 runner-hours; runs 46083436083,
  46083447454 and 46203061226 for the chunks, 46217598205 for the assembly and axiom audit).
  `Collatz/LongStopALCor.lean` turns any covering into the paper's form, without the additive
  constant: starting the backward chain at `31` (whose own trajectory is long, `σ_T(31) = 67`)
  instead of `4` gives infinitely many `n` with `σ_T(n) > γ log n` for the exact
  `γ = Q/(Q log 2 - P log 3)` (`al_paper_T`; Applegate and Lagarias count iterations of `T`), and
  with `σ(n) > γ_C log n` in standard steps, `γ_C = (P + Q)/(Q log 2 - P log 3)` (`al_paper_C`),
  whenever `2P ≤ Q` (`al_paper`). With `γ(14/29) ≥ 6.14316`, `γ_C(14/29) ≥ 9.10882` proved from
  Mathlib's 9-digit bounds on `log 2` and `log 3`, `al_paper_14_29` states Theorem 1.1 as written
  for a `14/29` covering; `scripts/gen_al.py` now also emits `long_stopping_AL_<P>_<Q>_paper`
  (and `_paper_num` for 28/59, 14/29, 15/31, 31/64, 20/41, 22/45, 24/49, 26/53 and 1/2, the last
  with the exact constants `2/log(4/3)` and `3/log(4/3)` from `al_paper_1_2`) in `Final` when
  `2P ≤ Q`, with its own audit. The first 14/29 and 28/59 assemblies predate this; the checker 4
  runs below prove the paper forms of 14/29, 15/31, 31/64, 20/41, 22/45, 24/49 and 26/53, and the
  checker 5 runs that of 1/2.
  The numeric paper forms are also stated by hand in `Collatz/LSA/Claims.lean`, using only
  `kstepT`, `step`, `Real.log` and `Set.Infinite`. After `Final`, `scripts/al_build.sh` compiles a
  check file from a fixed template, `theorem claim_check : Claims.paperNum_P_Q :=
  long_stopping_AL_P_Q_paper_num`, with its own axiom audit, so the kernel confirms that the
  generated theorem proves the hand-written statement and a reader does not have to read generated
  code.
  The ratio `15/31` (`γ ≈ 6.18963`, beyond the Applegate–Lagarias value) is proved with checker 3
  (below): `long_stopping_AL_15_31`, `long_stopping_AL_15_31_paper` and
  `long_stopping_AL_15_31_paper_num` (infinitely many `n` with `σ_T(n) > 6.18962 log n` and
  `σ(n) > 9.18460 log n`), each with a passing `#guard_msgs` axiom audit. The 11 105 chunk modules
  were checked on GitHub Actions in 16 jobs (run 46254585172); the assembly (635 `A` modules and
  `Final`) was run on a local machine, because it needs about 25 GB of memory and a GitHub runner
  has 16 GB (the GitHub assembly run 46267551598 hit the 350 min limit). The more compact chunk
  statement of checker 4 (`Collatz/LSA/V4.lean`) makes assemblies fit a runner: with it `14/29`
  was re-checked end to end in one GitHub Actions run (46343478655, 2 h 27 min, 26 runner-hours),
  and `15/31` too (46424372631, 2 h 59 min, 29.2 runner-hours), so no local assembly is needed.
  Assembly-only runs at `b59be9a` (46458128976, 46458147570, 46458167008, 46458186390) passed the
  claim check for 14/29, 15/31, 31/64 and 20/41, the 22/45 run 46489185494 for 22/45 and the 24/49 run 46589969677 for 24/49; for 26/53 the
  assembly run 47613383306 passed `Final` and its audit, and the claim check was run locally
  with the same commit and artifacts after the job reached its time limit; for 1/2 the second
  run 48613920585 passed the claim check against `Claims.paperNum_1_2` on GitHub Actions. The `K`, `A` and `Final` oleans of the checker 4
  runs of 4/9, 28/59, 14/29, 15/31, 31/64, 20/41, 22/45, 24/49 and 26/53 were replayed outside GitHub with `leanchecker`
  (333 847 `K` and 2 238 `A` modules, all passed, and the claim checks), and audited with `alcheck`. Details, hashes and the trust
  statement are in `data/al/PROVENANCE.md`.
  The generated files are now Lean `module`s (`gen_al.py --form module`, the default; `--form
  classic` writes the earlier files byte for byte), and so are the 22 library files they import
  (converted by `scripts/lean_modularize.py`). An assembly module imports its chunk modules
  privately, so `Final` and the claim check load no chunk olean at all; the assembly jobs download
  only the exported part `K*.olean` of each chunk olean, and the proofs (`.olean.private`) are kept
  as separate artifacts for the replay. `scripts/al_replay.sh` replays a check module by module with
  `leanchecker` and `alcheck` (`scripts/ALCheck.lean`, `lake build alcheck`): it refuses unless all
  three olean parts of every module are present (`leanchecker` passes a module whose private part is
  missing without checking any proof), checks that each exported part is a weakening of its private
  part, replays `Final` against the exported parts, and audits the axioms from the proof terms
  themselves, since Lean's `#print axioms` (and so the `#guard_msgs` audit in `Final`) reads the
  axiom lists stored in the imported oleans.
  The ratio `1/2` (`γ₀ = 2/log(4/3) ≈ 6.95212`, Amano's constant) is proved with checker 5
  (`Collatz/LSA/V5.lean`, soundness `Collatz/LongStopAL5.lean`; one certificate bit stream per
  leaf, about half the kernel time of checker 4) in module form. Its tree (30 809 812 leaves,
  about `1.1·10^13` kernel steps, found by `al_gpu` in 15.7 GPU-hours on an RTX 3080) is too large
  for the repository; it is the asset `tree-1-2.txt.xz` of the release `al-tree-1-2`, and the
  workflow checks its sha256 against `data/al/tree-1-2.txt.xz.sha256`. The 134 512 chunk modules
  were cut into 256 shards and checked in two runs from the same Lean sources: 48227102896
  (shards 0–127, 128 jobs of 119–232 min, 386.9 runner-hours; one job lost its runner and was
  re-run) and 48613920585 (shards 128–255, 378.9 runner-hours; one job lost its runner and was re-run; then the 3 938 `A` modules,
  `Final` with its axiom audit and the claim check against `Claims.paperNum_1_2`; 21 h 33 min wall
  time). It proves `long_stopping_AL_1_2`, `_paper` and `_paper_num`. Its oleans have not yet been
  replayed with `leanchecker` or audited with `alcheck`.
  `Collatz/LSA/V2.lean` (soundness `Collatz/LongStopAL2.lean`) runs exactly the same search with
  only raw recursors, a dedicated entry list type and no recomputed residues; the kernel checks
  it about 2.8 times faster with about 35% less memory. `gen_al.py` and `al.yml` use it by
  default (`--checker 2`); `--checker 1` regenerates the version 1 modules byte for byte (the
  28/59 and 14/29 checks above used version 1).
  `Collatz/LSA/V3.lean` (soundness `Collatz/LongStopAL3.lean`) checks a certificate instead of
  re-running the whole search: at every edge a bit mask selects the frontier entries to extend
  (`scripts/al_cert.c` computes the masks; any certificate is sound). The generated modules
  (`--checker 3`, `checker: "3"` in `al.yml`) take it encoded as one number (`V3.chunkN`); each
  chunk job computes the certificates of its own leaves. With `CT` certificates it was about 7
  times faster than version 2 on `15/31` and `28/59` samples, the number encoding adds about 10%.

### Results from recent papers

```lean
-- Rozier–Terracol 2025: a paradoxical pair (j, n) has 3^(s_j(n)) < 2^j yet T^j n ≥ n
theorem RozierTerracol.conjecture_of_finite_paradoxical
    (h : {p : ℕ × ℕ | Paradoxical p.1 p.2}.Finite) : Conjecture
-- Tao 2022: the Syracuse map Syr n = (3n+1)/2^ν₂(3n+1) and its valuation vector
theorem TaoSyracuse.affine (k n : ℕ) :
    2 ^ vsum (syrVec k n) * syracuse^[k] n = 3 ^ k * n + off (syrVec k n)
-- Bernstein 1994: Q⁻¹ as an explicit 2-adic series
theorem TwoAdic.conjecture_iff_bernstein :
    Conjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (n : ℤ_[2]) = Qequiv.symm (m * Ring.inverse 3)
-- Monks–Yazinski 2004
theorem TwoAdic.solenoidal_commute_iff (f : ℤ_[2] → ℤ_[2]) :
    (Solenoidal f ∧ ∀ x, T (f x) = f (T x)) ↔
      f = id ∨ f = Ω ∨ f = (fun _ => 0) ∨ f = (fun _ => -1)
-- Monks 2006: one arithmetic progression suffices
theorem MonksAP.conjecture_iff_arith_prog (a d : ℕ) (hd : 1 ≤ d) :
    Conjecture ↔ ∀ n, 1 ≤ a + d * n → ReachesOne (a + d * n)
-- Applegate–Lagarias 2006: the 3x+1 semigroup
theorem ALSemigroup.mem_S3_iff (q : ℚ) : q ∈ S3 ↔ 0 < q ∧ ¬ 3 ∣ q.den
```

- `Collatz/RozierTerracolParadox.lean` (O. Rozier, C. Terracol, *Paradoxical behavior in Collatz
  sequences*, arXiv:2502.00948): the bounds of Thm 2.4
  (`3^q n + 3^q - 2^q ≤ 2^j T^j n ≤ 3^q n + 2^(j-q)(3^q - 2^q)`), Lemma 2.5, Lemma 3.1 (windows
  `3^a < 2^b < (1 + 1/(4N-1)) 3^a` with `a` arbitrarily large, from Dirichlet approximation of
  `log₂ 3`), Thm 3.2 (an orbit that never drops below its start yields paradoxical pairs with
  unboundedly many odd steps) and Cor 3.3. The paper's enumeration of the known paradoxical
  sequences is not included.
- `Collatz/TaoSyracuseValuation.lean` (T. Tao, *Almost all orbits of the Collatz map attain almost
  bounded values*, Forum Math. Pi 10 (2022)): the elementary layer of the paper. The affine formula
  for `Syr^k`, uniqueness of the valuation vector, injectivity of `a ↦ F_k(a)` (Lemma 6.2), the
  exact count of odd `n < 2^M` with a given valuation vector (`2^(M-|a|-1)`, i.e. probability
  `2^-|a|`), and `Syrac(ℤ/3^k)` as a `PMF` with the compatibility (1.22). The main theorem is not
  formalized.
- `Collatz/BernsteinFormula.lean` (D. J. Bernstein, *A non-iterative 2-adic statement of the 3N+1
  conjecture*, Proc. AMS 121 (1994)): `Q⁻¹(∑ 2^(dᵢ)) = -∑ 2^(dᵢ) 3^(-(i+1))`, in infinite and finite
  form, and the conjecture in Bernstein's form.
- `Collatz/AutoconjugacyOmega.lean` (K. G. Monks, J. Yazinski, *The autoconjugacy of the 3x+1
  function*, Discrete Math. 275 (2004)): `Ω = Q⁻¹ ∘ (x ↦ -1 - x) ∘ Q` is an isometric, Haar-measure
  preserving involution without fixed points that commutes with `T` and flips every parity; it and
  the identity are the only injective solenoidal maps commuting with `T`.
- `Collatz/MonksArithProg.lean` (K. M. Monks, *The sufficiency of arithmetic progressions for the
  3x+1 conjecture*, Proc. AMS 134 (2006)): every class `m` with `3 ∤ m` has arbitrarily large
  `T`-ancestors in every residue class `a mod d` (`exists_pred_mod`), hence the conjecture, the
  divergence question and the cycle question each reduce to any one arithmetic progression.
- `Collatz/ApplegateLagariasSemigroup.lean` (D. Applegate, J. C. Lagarias, *The 3x+1 semigroup*,
  J. Number Theory 117 (2006)): Theorem 1.1 in full, `S3 = {q > 0 : 3 ∤ den q}`, with the weak
  conjecture and the wild-numbers characterisation as corollaries. The finite certificate of
  Table 3 and the residue cover are checked by `decide +kernel` in
  `Collatz/ApplegateLagariasSemigroup/Cert.lean` (generated by `scripts/al_semigroup_cert.py`).
  Lemmas 2.3 and 3.2 are proved in a modified form (see the docstrings).
- `Collatz/OptimalCycleMin.lean` (L. Halbeisen, N. Hungerbühler, *Optimal bounds for the length of
  rational Collatz cycles*, Acta Arith. 78 (1997)): Lemma 2 (`2^j T^j x = 3^(s_j x) x + φ(w)`),
  Lemma 4 (position form), Lemma 5 / Corollary 1 (every word has a rotation with `φ ≤ M_{l,k}`;
  every rotation of the Christoffel word has `φ ≥ M_{l,k}`), Lemma 7 (`k ↦ M_{l,k}` strictly
  increasing), Theorem 4 for cycles of `kstepT` in `ℕ` (also with `k` replaced by
  `⌊l log_3 2⌋ = Nat.log 3 (2^l)`) and Lemma 9 (gcd of `φ` over the rotations). This is a
  structural (optimal) criterion; no new numeric cycle-length bound is derived from it.
- `Collatz/ConjugacyOrder.lean` (D. J. Bernstein, J. C. Lagarias, *The 3x+1
  conjugacy map*, Canad. J. Math. 48 (1996)): `Q mod 2^k` (`qPerm k`, a permutation of
  `Fin (2^k)`) has order exactly `2^(k-4)` for `k ≥ 6` (Corollary 3.1a, `orderOf_qPerm`), also in
  2-adic form for `Φ = Q⁻¹` (`conj_iterate_dvd`, `conj_iterate_five`). Also Lemma 3.1, Lemma 5.1,
  Theorem 5.1, Corollary 5.1(ii) and Theorem 3.1 (stability of inert cycles, for `Φ` on `ℤ₂` and
  for `σ_n = Φ mod 2^n`), and the three long odd cycles (those of 5, 9, 41). Lemma 5.1 is proved
  through the `Q`-side congruence instead of Bernstein's formula.

### The 2-adic map

`T x = (x + par x (2x + 1)) / 2` on `ℤ_[2]` extends `kstepT` (`T_natCast`), and
`Q x = ∑' i, par (T^[i] x) 2^i` reads the parity sequence as a 2-adic integer.

```lean
noncomputable def Qequiv : ℤ_[2] ≃ᵢ ℤ_[2]                       -- isometric bijection
theorem Qequiv_conj (x : ℤ_[2]) : Qequiv (T x) = shift (Qequiv x)
theorem card_periodic {p : ℕ} (hp : 1 ≤ p) : Nat.card {x : ℤ_[2] // T^[p] x = x} = 2 ^ p
theorem periodic_rational {p : ℕ} (hp : 1 ≤ p) {x : ℤ_[2]} (hx : T^[p] x = x) :
    ∃ a b : ℤ, Odd b ∧ (b : ℤ_[2]) * x = a
theorem T_measurePreserving : MeasurePreserving T μ μ
theorem T_ergodic : Ergodic T μ
theorem T_exact (hS : ∀ n, ∃ E, MeasurableSet E ∧ S = T^[n] ⁻¹' E) : μ S = 0 ∨ μ S = 1
theorem T_mixing (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => μ (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ A * μ B))
theorem paritySeq_measurePreserving : MeasurePreserving paritySeq μ bernoulli
theorem odd_fraction_ae : ∀ᵐ x ∂μ, Tendsto (fun n => (oddCount2 n x : ℝ) / n) atTop (𝓝 (1 / 2))
theorem oddCount2_clt (hZ : HasLaw Z (gaussianReal 0 (1 / 4)) P') :
    TendstoInDistribution (fun n x => ((oddCount2 n x : ℝ) - n / 2) / √n) atTop Z (fun _ => μ) P'
theorem orbit_equidistributed_mod : ∀ᵐ x ∂μ, ∀ k d : ℕ, d < 2 ^ k →
    Tendsto (fun n => #{i < n | (T^[i] x).appr k = d} / n) atTop (𝓝 (2 ^ k)⁻¹)
theorem conjecture_iff_three_mul_Q : Conjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, 3 * Q (n : ℤ_[2]) = z
```

- `Collatz/Lagarias.lean`: the finite-level content (`parityVec k` permutes residues mod `2^k`,
  levels are compatible, `parityVec k (T n) = parityVec (k+1) n / 2`).
- `Collatz/TwoAdic.lean`, `Collatz/Periodic.lean`: `2^k ∣ Q x - Q y ↔ 2^k ∣ x - y`; the range is
  closed and dense. Periodic points of the shift are `a / (1 - 2^p)`.
- `Collatz/Haar.lean`: Haar measure on `ℤ_[2]` with `μ (closedBall a (2^-k)) = 2^-k`; balls form a
  π-system generating the (scoped) Borel σ-algebra.
- `Collatz/Ergodic.lean`, `Collatz/Mixing.lean`: `μ (B ∩ shift^[k] ⁻¹' E) = 2^-k μ E` for balls `B`
  of radius `2^-k`; mixing extends from cylinder sets by approximation.
- `Collatz/Bernoulli.lean`, `Collatz/LLN.lean`, `Collatz/CLT.lean`, `Collatz/Equidist.lean`: the
  parities are i.i.d. fair coins; Mathlib's strong law and CLT, and a block strong law for windows.
- `Collatz/Bernstein.lean`: `3 Q 1 = -1`; conversely the integers `3 Q (T^m n)` eventually lie in
  `{-3, -2, -1, 0}`, where `Q` is injective.

## Large verification (`CollatzBig`)

| Instance | Range | Chunks | Main theorems |
| --- | --- | --- | --- |
| `CollatzBig.All` | `n < 2^32` | 6008 (`Res*`, `Cyc*`) | `descends_below`, `cycle_length_ge` (205078) |
| `CollatzBig.Ext` | `n < 434·2^24` | +4255 (`Ext*`, `ExtCyc*`) | `descends_below`, `cycle_length_ge` (492531), `stopsBy_iff_goodSet` |
| `CollatzBig.Big40` (compiled off CI, see below) | `n < 2^40` | 1299 modules (`B40/R*`, `B40/Y*`), 662899 declarations | `descends_below`, `cycle_length_ge` (27869189), `stopsBy_iff_goodSet` (level `< 17087915`) |
| `CollatzBig.Circuit` | — | `CircuitCert` | `no_circuit` |
| `CollatzBig.MCycle` | — | `MCycleCert` | `reachesOne_of_blocks_le_13` … `_469` |
| `CollatzBig.MCycleTwoAdic` | — | — (certificates in `Collatz/Log23Chain.lean`) | `reachesOne_of_blocks_le_14` … `_470` |
| `CollatzBig.Cycle40` (compiled after `Big40`) | from `n < 2^40` | — (certificates in `Collatz/Log23Chain.lean`) | `no_circuit` (`k < 3149971404836`), `reachesOne_of_blocks_le_6` … `_13421` |
| `CollatzBig.Cycle40TwoAdic` (compiled after `Big40`) | from `n < 2^40` | — | `reachesOne_of_blocks_le_7` … `_13422` |

Chunk theorems are `kallFrom (resCheck 24 256 1000) lo len = true` and similar, proved by
`decide +kernel` (the kernel has GMP-accelerated `Nat`). Chunk modules import only the Mathlib-free
`Collatz.Defs`, `Collatz.ExtDefs` or `Collatz.CoeffStopDefs`, so they compile independently on several machines. The
extension adds `256 ≤ m < 434` with a sieve over residues mod `2^20`.

```sh
gcc -O2 -o plan scripts/plan.c && ./plan 24 256 > plan.txt   # regenerate (byte-identical) chunks
python3 scripts/gen_big.py 24 256 1000 6000 8 plan.txt
gcc -O2 -o plan_ext scripts/plan_ext.c && ./plan_ext 20 4 256 434 1000 > plan_ext.txt
python3 scripts/gen_ext.py 20 4 256 434 1000 plan_ext.txt CollatzBig
lake build Collatz
scripts/distributed/run.sh WORKDIR local:16 otherhost:16      # compile all 10267 chunks with lean -o
scripts/distributed/watch.sh WORKDIR                          # completion, failures, dead workers, stalls
scripts/assemble_big.sh                                       # All, Bridge, CoeffStop, Audit
scripts/assemble_ext.sh                                       # Ext, Circuit, MCycle(TwoAdic), audits
```

Remote hosts need a copy of the project with `lake build Collatz.Defs Collatz.ExtDefs Collatz.CoeffStopDefs`.

The verification up to `2^40` (`CollatzBig.Big40`) uses the faster checker `resExt8`
(`Collatz/Big40Defs.lean`: eight accelerated steps per kernel step through a packed table, and a
`Bool`/`Nat.rec` form of `cert`, about 12 times faster than `resExt`), a sieve from `2^26` down
to `2^32` for `1 ≤ m < 256`, and the base range `n < 2^32` of `CollatzBig.All`. Each chunk module
is one `big40_chunk` command (`Collatz/Big40Chunk.lean`) with the boundaries of its 512
declarations, combined inside the module. About 550 CPU-hours on a fast desktop CPU; on the
rented server CPUs of the actual run a module took about an hour (mean 3631 s) and at most 2.2 GB:

```sh
gcc -O2 -fopenmp -o plan40 scripts/plan40.c
./plan40 26 6 1 256 125 4000000 > decls.txt                      # about 2.5 minutes on 2 threads
python3 scripts/gen_big40.py 26 6 1 256 125 decls.txt .          # byte-identical CollatzBig/B40, Big40
QUEUE=CollatzBig/B40/queue.txt scripts/distributed/run.sh WORKDIR local:8 otherhost:16
scripts/assemble_big.sh                                          # the base range
scripts/big40_build.sh Big40 B40                                 # Big40, Cycle40(TwoAdic), axiom audits
```

On GitHub Actions this is `.github/workflows/big40.yml` (resumable, split over several dispatches);
rented hosts are described in `scripts/akash/README.md`.
The same steps run on GitHub Actions in `.github/workflows/big.yml` (200 parallel jobs).
The last clean rebuild on our machines (the 10263 `Res`/`Cyc`/`Ext` chunks from `git archive` of two
commits with byte-identical chunk sources, about 92 hours of compute, then assembled and audited)
and the `2^40` run (7311 modules: the 1299 `B40` chunks, the 6008 `Res`/`Cyc` chunks of the base
and `Cst0`–`Cst3`, compiled on four rented Akash Network servers in about 12.5 hours, 1381
CPU-hours, US$9.39; then assembled, audited and replayed with `leanchecker` locally) are documented
in [`CollatzBig/PROVENANCE.md`](CollatzBig/PROVENANCE.md).

## Repository layout

| Path | Content |
| --- | --- |
| `Collatz/Basic.lean`, `Descent.lean`, `Residue.lean`, `Verify.lean`, `Main.lean` | Definitions, reduction to descent, residue certificates, `n < 1024` |
| `Collatz/Defs.lean`, `Kernel.lean`, `ExtDefs.lean`, `ExtKernel.lean`, `CoeffStopDefs.lean` | Mathlib-free kernel checkers and their soundness |
| `Collatz/Big40Defs.lean`, `Big40Cert.lean`, `Big40Chunk.lean`, `Big40Kernel.lean` | Checkers, convergent certificates, chunk commands and soundness for `n < 2^40` |
| `Collatz/Cycle.lean`, `CycleBound.lean`, `NatCycles.lean`, `Circuit.lean`, `MCycle.lean`, `MCycleTwoAdic.lean` | Cycle constraints |
| `Collatz/PowRatio.lean`, `Log23Chain.lean`, `Cycle40.lean`, `Log23Conv.lean`, `CircuitTwoAdic.lean`, `Cycle40TwoAdic.lean` | Bounds on `2^x/3^y` without large numerals (`scripts/log23_chain.py`, `scripts/log23_conv.py`); circuits and `m`-cycles from `n < 2^40`; circuits with `k < 10^490`, unconditionally; `m`-cycles, 2-adic form |
| `Collatz/ThirdParty/EvanOman/TwoLogBound.lean`, `Collatz/CircuitFull.lean` | EvanOman's Baker-free measure for `\|S log 2 - K log 3\|` (copied, MIT, see `THIRD_PARTY_NOTICES.md`); Steiner's theorem `no_circuit` |
| `Collatz/Terras.lean`, `Korec.lean`, `StoppingTime.lean`, `StoppingDist.lean`, `TerrasD.lean`, `CoeffStop.lean` | Density and stopping times |
| `Collatz/Crandall.lean`, `Krasikov.lean`, `KrasikovGen.lean`, `KrasikovGen1.lean`, `KrasikovGen1H11.lean`, `K1H11/`, `KLDefs.lean`, `KrasikovKL.lean`, `KrasikovKLTarget.lean`, `KrasikovKL14.lean`, `KL14/`, `LongStop.lean`, `LongStopGen.lean`, `LongStop12.lean`, `LS12/`, `LongStopFast.lean`, `LSF/`, `LongStop15.lean`, `LS15/` | Integers reaching 1, long trajectories |
| `Collatz/LongStopAL.lean`, `LongStopAL2.lean`, `LongStopAL3.lean`, `LongStopALCor.lean`, `LSA/`, `data/al/` | Applegate–Lagarias tree search (trees for `.github/workflows/al.yml`), paper-form corollary |
| `Collatz/Lagarias.lean`, `TwoAdic.lean`, `Periodic.lean`, `Haar.lean`, `Ergodic.lean`, `Mixing.lean`, `Bernoulli.lean`, `LLN.lean`, `CLT.lean`, `Equidist.lean`, `Bernstein.lean`, `BernsteinFormula.lean`, `AutoconjugacyOmega.lean`, `ConjugacyOrder.lean` | The 2-adic map |
| `Collatz/RozierTerracolParadox.lean`, `TaoSyracuseValuation.lean`, `MonksArithProg.lean`, `ApplegateLagariasSemigroup.lean`, `OptimalCycleMin.lean` | Results from recent papers |
| `CollatzKL/` | Krasikov–Lagarias certificate at level 15 (separate Lake library, `lake build CollatzKL`) |
| `CollatzTest/` | Axiom audit and headline statements (`lake test`) |
| `CollatzBig/` | Generated chunk modules, assembly, audits, `PROVENANCE.md` |
| `scripts/` | Generators, certificate searches, distributed build scripts |

## License

[MIT](LICENSE). `Collatz/ThirdParty/EvanOman/` is copied from `EvanOman/collatz-lean` (MIT,
copyright EvanOman); its notice is in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
