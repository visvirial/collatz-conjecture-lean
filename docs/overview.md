# Partial results on the Collatz conjecture, formalized in Lean 4

*An overview of the `collatz-conjecture-lean` development.*

## Abstract

We describe a Lean 4 + Mathlib formalization of a broad selection of partial results on the
Collatz (3x+1) problem. It contains (i) kernel-checked verifications that every
`2 ≤ n < 2^40` drops below itself, and the resulting lower bound `27 869 189` on the length
of a nontrivial cycle (Eliahou's bound; the range `7 281 311 744` and the bound `492 531` are
re-verified in CI, the range `2^40` was compiled once, off CI); (ii) Steiner's theorem on 1-cycles without Baker's theorem (the only
circuit is `1 → 2 → 1`), from EvanOman's Baker-free irrationality measure for `log₂ 3` (copied
from `EvanOman/collatz-lean` under the MIT license) and our bounded form with no analytic input
(no nontrivial circuit with fewer than `10^490` odd steps, with no verification hypothesis), and a
Baker-free bounded form of Simons–de Weger's theorem on `m`-cycles (up to `m = 13 422`); (iii) the density theorems of Terras, Everett and Korec, the exact
distribution of stopping times and Lagarias' exponential tail bound, and Terras' coefficient
stopping time conjecture up to level `17 087 914`; (iv) lower bounds for the number of integers
reaching 1 (Crandall; Krasikov's method and the Krasikov–Lagarias difference inequalities, exponent `0.8724`, `0.8812` in an optional library, and `0.8892` and `0.903` checked on GitHub Actions) and for the length of convergent trajectories
(one-step potentials, constant `5.789`; the Applegate–Lagarias tree search re-run in the kernel
with ratios from `28/59` to `1/2`, constants from `5.82` through `6.14316` (Applegate and Lagarias' own) and `6.48486`, beyond theirs, up to the random-walk constant `2/log(4/3) ≈ 6.95212` at `1/2`, Amano's bound); (v) the 2-adic theory of the map: Lagarias' conjugacy as an
isometric bijection of `ℤ₂`, periodic points, Haar measure preservation, exactness, strong mixing,
the Bernoulli isomorphism, the strong law, the central limit theorem, equidistribution,
Lagarias' 2-adic form of the conjecture (`3Q(n) ∈ ℤ`), Bernstein's explicit formula for `Q⁻¹`
and the Monks–Yazinski autoconjugacy `Ω`; and (vi) parts of two recent papers (Rozier–Terracol on
paradoxical sequences, the elementary layer of Tao's Syracuse valuation analysis); and (vii)
Conway's theorem that reaching 1 under generalized Collatz maps is undecidable. The conjecture
itself is not proved. All constants of the `Collatz` library (including auxiliary and generated
ones), all `CollatzBig` headline theorems and the generated `long_stopping_AL_<P>_<Q>(_paper, _paper_num)` of the ratios checked so far (28/59 to 1/2, 7.3) use only the
axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`.

## 1. Introduction

The Collatz map sends `n` to `n/2` if `n` is even and to `3n+1` if `n` is odd; the conjecture
states that every positive integer eventually reaches 1. It remains open. A large literature
proves partial results: density statements, constraints on hypothetical cycles, lower bounds on
the set of integers that reach 1, and a detailed theory of the map's 2-adic extension
[Lagarias 1985, Wirsching 1998]. Computations have verified the conjecture far beyond the range
treated here.

This development formalizes a representative core of that literature in a single Lean library.
Its distinctive features are:

- **Kernel-checked computation without `native_decide`.** Large finite checks are written as
  `Nat.rec`/`Bool` functions with soundness proofs and evaluated by `decide +kernel`, which uses
  the kernel's GMP-backed `Nat` arithmetic. Nothing is trusted beyond the Lean kernel.
- **Mechanical trust checks.** `lake test` collects the axioms of every declaration of the `Collatz`
  library and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`; a second
  test file restates the main `Collatz.*` theorems. The large verifications carry their own
  `#guard_msgs` axiom audits.
- **Reproducible provenance.** The 10 263 residue and cycle chunks of the verification up to
  `434·2^24` were rebuilt from `git archive` (of two commits with byte-identical chunk sources) on
  our machines, and the 7311 chunk modules of the verification up to `2^40` (1299 new ones on top
  of the `2^32` base) were compiled from `git archive` on rented servers and assembled, audited
  and replayed with `leanchecker` locally; hashes, timings and the assembly are recorded in
  `CollatzBig/PROVENANCE.md`. A GitHub Actions workflow (`big.yml`) recompiles all 10 267 chunks up
  to `434·2^24` from source and reruns the assembly and audits; the `2^40` verification is not
  part of CI (`big40.yml` can compile it, split over several dispatches).
- **Baker-free cycle results.** Mathlib has no theory of linear forms in logarithms. We replace
  Baker-type bounds by explicit Farey pairs for `log₂ 3` certified in the kernel, combined with
  the verified range. This yields bounded versions of results that are proved in the literature
  with Baker's theorem.

### Provenance of this work

The library was written over two days (2026-11-27 and 2026-11-28, JST) by an AI assistant (Claude)
working with the repository owner, with distributed computation on the owner's machines and on
GitHub Actions. All statements were checked by the Lean kernel, and the repository was reviewed by
independent automated passes (statement audit, adversarial checks of claims). Section 11 lists what
is not covered.

## 2. Setting and conventions

- `step n` is the Collatz map, `ReachesOne n := ∃ k, step^[k] n = 1`,
  `Conjecture := ∀ n ≥ 1, ReachesOne n`, and `Descends n := ∃ k ≥ 1, step^[k] n < n`.
- The accelerated map is `T n = kstepT n = n/2` (even) or `(3n+1)/2` (odd);
  `s_j(n) = oddCount j n` counts the odd values among `n, T n, …, T^(j-1) n`.
- `ReachesOne n ↔ ∃ j, kstepT^[j] n = 1` (`reachesOne_iff_exists_kstepT`), and
  `Conjecture ↔ ∀ n ≥ 2, Descends n` (`conjecture_iff_descends`).
- Cycle lengths are counted in `step` units (`IsCycle n p`); the literature often counts
  `T`-steps, which equals the number of even steps (`card_evens_kstepT`). We give both.

## 3. Finite verification

### 3.1 Residue certificates

Write `n = 2^k m + r`. While the coefficient of `m` is even, the parity of `a m + b` is that of
`b`, so the orbit of the whole class is an affine function of `m` (`step_affine`). `cert k r`
runs this symbolically; once the form is `a' m + b'` with `a' < 2^k` and `b' ≤ r`, every
`n ≥ 2^k` in the class descends (`descends_of_cert`). Mod `2^10`, 64 classes survive, so the
conjecture is equivalent to descent in those classes (`conjecture_iff_survivors_descend`).

### 3.2 Chunked kernel checks

`resCheck k M fuel r` either certifies `r` and checks `r` itself, or checks every
`n = 2^k m + r` with `m < M` by iterating `kstepT` up to `fuel` times. The range `n < 2^32` uses
`k = 24`, `M = 256`, `fuel = 1000`: the `2^24` residues are split into 6000 cost-balanced chunks
(about `5·10^5` accelerated steps each), each a theorem
`kallFrom (resCheck 24 256 1000) lo len = true := by decide +kernel`. A C mirror (`plan.c`)
estimates the cost of every residue (286 581 survivors mod `2^24`, `3.0·10^9` steps in total,
at most 447 steps per number). The chunks are combined by a balanced tree of explicitly typed
`kallFrom_append` theorems.

The extension to `434·2^24` adds `256 ≤ m < 434` without touching the existing chunks. A sieve
walks each residue mod `2^20` down four levels, trying `cert` at every node, so only the 286 581
survivors mod `2^24` are checked directly (4235 chunks, 32 million `certAux` iterations instead of
81 million for a flat design).

Chunk modules import only a Mathlib-free definitions file, so they load quickly and compile
independently with `lean -o` on several machines (`scripts/distributed/`). Kernel memory grows
with the work in one declaration (roughly 9 GB per million steps, as observed in our runs), which fixes the chunk size;
each chunk takes 30–45 s and about 4.5 GB.

### 3.3 Provenance

The chunks were recompiled from `git archive`: 6008 chunks for `2^32` from commit `8878d4d` (53.9 CPU
hours on two machines) and 4255 for the extension from commit `49a126a`, whose chunk sources are
byte-identical (about 38 hours on three machines), all
successful; infrastructure failures (a missing dependency on one host, two ssh resets) were
requeued and recorded. The assembly then compiled the combining modules and the axiom audits.
The 7311 chunk modules of the verification up to `2^40` (§3.4) were compiled from `git archive` of
commit `37c8893` on four rented servers (Akash Network; about 12.5 hours of wall clock, 1381
CPU-hours, US$9.39) and assembled locally. The source and build-product hashes are in
`CollatzBig/PROVENANCE.md`.

### 3.4 Up to `2^40`

`CollatzBig.Big40` (generated by `scripts/gen_big40.py`) extends the range to `n < 2^40`. The base
`n < 2^32` is `CollatzBig.descends_below`; `descends_of_resExt8` (`Collatz/Big40Kernel.lean`)
accepts any verified range below `2^k M0` as its base. The checker `resExt8 26 6 1 256 125` walks
the sieve from `2^26` to `2^32` and checks the survivors for `1 ≤ m < 256`; mod `2^32`, 41 347 483
classes survive (0.96 %), i.e. `1.05·10^10` numbers. Two changes make the kernel check about 12
times faster than `resExt` on the same chunk: `kstep8` performs eight accelerated steps at once
(`T^8 (256 q + r) = 3^(s_8 r) q + T^8 r`, with the 256 pairs packed into one numeral and the
table checked by `decide +kernel`), and `cert8` is `cert` written with `Nat.rec`, `Bool` and the
`Nat` functions applied directly (proved equal to `cert`), which spares the kernel the instance
unfolding. `kdesc8` compares only every eight steps, so the step bound is `8 · 125 = 1000`, as
before, and the coefficient stopping time argument carries over (level `< 17 087 915`).

The planner `scripts/plan40.c` mirrors the checker exactly (at most 69 blocks of eight steps are
needed, fuel 125) and balances 662 683 declarations of about 3 s each (cost model fitted on test
chunks: 32 µs per `certAux` iteration, 30 µs per number, 20 µs per block); 512 of them form one
module, so the sources stay small (6.5 MB). Model total: about 545 CPU-hours on a desktop CPU;
two compiled sample modules took 3–9 % less than the model, with at most 4.5 GB per process.
Before the run, the final theorems were checked against stand-ins for the chunk results, and the
whole path (chunks, assembly, audit) on a small range with a generated base.

The run (2026-12-10/11) compiled the 1299 chunk modules, together with the 6000 `Res`, 8 `Cyc`
and 4 `Cst` modules of the `2^32` base, one module per single-threaded `lean -o` process on four
rented servers: a full chunk module (512 declarations) took 37–83 minutes (mean over all 1299
modules 61 minutes, about 2.4 times the desktop model on these server CPUs) and at most 2.2 GB, 1310 CPU-hours for the 1299 modules and 1381 in all. The
assembly `CollatzBig.Big40` (7 s, 9.0 GB), `Cycle40`, `Cycle40TwoAdic` and their `#guard_msgs`
audits were compiled locally (34 s in all) on top of the copied oleans, and `leanchecker` replayed
the three assembly modules. The main theorems are

```lean
theorem CollatzBig.Big40.descends_below : ∀ n, 2 ≤ n → n < 1099511627776 → Descends n
theorem CollatzBig.Big40.cycle_length_ge (hc : IsCycle n p) (hnr : ¬ ReachesOne n) : 27869189 ≤ p
theorem CollatzBig.Big40.stopsBy_iff_goodSet (hk : k < 17087915) (hn : 2 ≤ n) :
    (∃ j ∈ Icc 1 k, kstepT^[j] n < n) ↔ n % 2 ^ k ∈ goodSet k
```

## 4. Cycles


### 4.1 Length of a nontrivial cycle

For a cycle with `a` even and `b` odd steps, `2^a ∏ xᵢ = ∏ (3xᵢ + 1)` over its odd elements, so
`3^b < 2^a`, and `m^b 2^a ≤ (3m+1)^b` if all odd elements are `≥ m`. Taking logarithms,
`b log₂ 3 < a ≤ b log₂ 3 + b/(3m ln 2)`. `cycCheck2 N b` refutes this pair using only the
convergents `176251/111202 < log₂ 3 < 301994/190537` and `log 2 > 0.6931471803`, so it is cheap
for every `b` (`Collatz/CycleBound.lean`). With the verified range `N = 434·2^24`, a nontrivial
cycle has at least 190 537 odd and 301 994 even steps, hence length `≥ 492 531`
(`CollatzBig.Ext.cycle_length_ge`). The threshold `N ≥ 7 269 381 033` where the bound jumps from
79 335 to 190 537 odd steps was located exactly; since `190537` is the convergent's denominator,
no larger verified range improves the bound with these convergents. With the next ones,
`16785921/10590737 < log₂ 3 < 17087915/10781274` (`cycCheck3`, certified by split powers of about
`1.7·10^7` bits), the bound jumps to 10 781 274 odd and 17 087 915 even steps (length
`≥ 27 869 189`) once `N > 9.8457·10^11 ≈ 0.896·2^40`. With `N = 2^40` (§3.4) this is
`CollatzBig.Big40.odds_card_ge`, `evens_card_ge` and `cycle_length_ge`. Eliahou [1993] proved
the same `17 087 915` (elements of a `T`-cycle); it is again the most these
convergents can give.

### 4.2 Circuits (1-cycles)

A circuit (`k` odd steps followed by `l` even steps) satisfies `2^(k+l) n + 2^k = 3^k n + 3^k`,
so `0 < (k+l) - k log₂ 3 < 1/(n ln 2)`. If `a/b < log₂ 3 < c/d` are adjacent Farey fractions
(`bc - ad = 1`), every fraction strictly between them has denominator `≥ b + d`, and the remaining
lattice points `s(c,d) - t(a,b)` are excluded by size; the single critical point `(K,k) = (c,d)`
is excluded because the resulting `n` is not an integer. With `n ≥ 7 281 311 744` and the pair
`9809721694/6189245291 < log₂ 3 < 630138897/397573379`, every circuit with
`k < 6 586 818 670` is `1 → 2 → 1` (`CollatzBig.Circuit.no_circuit`). Steiner [1978] excluded all
nontrivial circuits using Baker's theorem. With `n < 2^40` verified, the integrality step is
replaced by the 2-adic size bound below (lattice points `s(c,d) - t(a,b)` with `1 ≤ s < S` have
`k ≡ s d (mod b)`, hence `n ≥ 2^(s d mod b) - 1`; those with `s ≥ S` are excluded by the range),
and the large powers by the chained rational bounds of `Collatz/Log23Chain.lean`: with the pair
`1193652440098/753110839881 < log₂ 3 < 3798934114911/2396860564955`, every circuit with
`k < 3 149 971 404 836` is trivial (`Collatz.Cycle40.no_circuit` with the range as a hypothesis,
`CollatzBig.Cycle40.no_circuit` with `CollatzBig.Big40.descends_below`). Both bounded forms are
superseded by the full theorem below.

**Unconditional form.** The verified range is not needed. Along the odd run
`2 (T x + 1) = 3 (x + 1)`, so `2^k (T^k n + 1) = 3^k (n + 1)` and `n ≡ -1 (mod 2^k)`
(`IsCircuit.two_pow_dvd`): a circuit with `k` odd steps starts at `n ≥ 2^k - 1`. This is
classical (Davison [1977] writes the start as `2^k h - 1`; Simons–de Weger [2005, §1.4] and
Hercher [2023, Lemma 8] state `n ≥ 2^k - 1`), and the same 2-adic Farey argument is formalized in
other Lean repositories with smaller bounds (`bohemian-miser/solve-collatz`: `k ≤ 10 781 273`;
`moreisee/collatz-conjecture-lean`: `k ≥ 971`); `EvanOman/collatz-lean` proves the full Steiner
theorem unconditionally from a Baker-free irrationality measure (we built its commit `e7f1b6d`:
axioms propext, Classical.choice, Quot.sound; `leanchecker --fresh` passes), which supersedes the
bounded form below for circuits; we now use its measure, see **Full theorem** below. Only the size of the certificate below is new (report, "Circuits and m-cycles without Baker's theorem"). Circuits with
`k < 1636` are excluded from the verification of `n < 1024` (`no_circuit_lt_1636`). For
`k ≥ 1636`, `n ≥ 2^1636 - 1`, and the plain Farey argument applies to every pair with
`2^c / 3^d ≥ 1 + 1/M`, `M < 2^1636` (`circuit_k_ge_of_farey_two_pow`). For consecutive
convergents the gap `2^c/3^d - 1` is about the reciprocal of the next denominator, so all
convergent pairs up to about `10^491` qualify; the only limit is the certificate chain.
`Collatz/Log23Conv.lean` (generated by `scripts/log23_conv.py`) bounds `2^x / 3^y` for the
convergents `p_n/q_n` of `log₂ 3` by multiplying rational bounds with denominator `Q = 2^B` along
`(p_(n+1), q_(n+1)) = a_(n+1) (p_n, q_n) + (p_(n-1), q_(n-1))`, the multiple `a_(n+1) (p_n, q_n)` by
binary doubling (937 convergents, 2625 nodes). A rounding error made at `(p_n, q_n)` enters the
final node with multiplicity about `q_final / q_n`, so the accumulated relative error is about
`q_final 2^-B` while the gap to resolve is about `1/q_final`; hence `B = 3320 ≈ 2 log₂ 10^490 + 64`.
No power with a large exponent is evaluated. With the consecutive convergents `a/b < log₂ 3 < c/d`
with `b + d ≥ 10^490`, every circuit with `k < 10^490` is `1 → 2 → 1`
(`Collatz.no_circuit_lt_ten_pow_490`; no descent hypothesis, in the `Collatz` target). Going further
would only need a longer chain (after this theorem, `n ≥ 2^(10^490) - 1` for any remaining circuit,
so `M` is no longer a constraint); the generated file grows quadratically with the exponent.

**Full theorem.** An effective irrationality measure removes the need for a longer chain.
`Collatz/ThirdParty/EvanOman/TwoLogBound.lean` is copied (809 lines, proofs unchanged, namespace
renamed to `Collatz.ThirdParty.EvanOman`, MIT notice in `THIRD_PARTY_NOTICES.md`) from
`Collatz/Theory/EffectiveIrrationality.lean` of `EvanOman/collatz-lean`, commit `e7f1b6d`, by
EvanOman. It proves, without Baker's theorem (signed moments of an explicit kernel on `[6, 9]`
approximating `log(4/3)` and `log(9/8)` simultaneously, and a determinant criterion),

  `1 / (10^1300 K^600) ≤ |S log 2 - K log 3|`   for all `S`, `K > 0`  (`two_log_power_bound`).

For a circuit, with `D = 2^K - 3^k`, the circuit equation gives `n D < 3^k` and
`0 < K log 2 - k log 3 ≤ D / 3^k`, so `n < 10^1300 k^600` (`IsCircuit.lt_ten_pow_mul`). Together
with `n ≥ 2^k - 1` this forces `k < 2^20` (`ten_pow_mul_lt_two_pow`), and the bounded form finishes
(`Collatz/CircuitFull.lean`, in the `Collatz` target):

```lean
theorem Collatz.no_circuit {n k l : ℕ} (hc : IsCircuit n k l) : n = 1 ∧ k = 1 ∧ l = 1
theorem Collatz.reachesOne_of_isCircuit {n k l : ℕ} (hc : IsCircuit n k l) : ReachesOne n
```

This is Steiner's theorem (Steiner 1978, who used Baker's theorem); the Baker-free analytic input
is EvanOman's, and `EvanOman/collatz-lean` also states the full theorem for its own formulation
(`steiner_one_circuit_unconditional`). The two new modules compile in about 27 s and 9 s on one thread
(peak memory 7.4 GB, mostly the Mathlib import).

### 4.3 Cycles with few odd blocks

For a cycle of length `K` with `k` odd steps, `m` maximal odd blocks and all elements `≥ N`, a
product identity in which only block starts contribute gives `N^m 2^K ≤ (N+1)^m 3^k`, i.e.
`0 < K ln 2 - k ln 3 ≤ m ln(1 + 1/N)`. A Farey pair whose gap exceeds `m ln(1+1/N)` excludes all
lattice points, which gives (`CollatzBig.MCycle`):

| odd blocks `m ≤` | 13 | 38 | 63 | 68 | 88 | 469 |
| --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with fewer odd steps than | 397 573 379 | 171 928 773 | 118 212 940 | 64 497 107 | 64 497 107 | 10 781 274 |

With `N = 2^40` and the chained bounds of `Collatz/Log23Chain.lean` instead of large numerals
(`CollatzBig.Cycle40`):

| odd blocks `m ≤` | 6 | 11 | 68 | 116 | 1967 | 5785 | 9603 | 13 421 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| no nontrivial cycle with fewer odd steps than | 137 528 045 312 | 72 057 431 991 | 6 586 818 670 | 6 586 818 670 | 397 573 379 | 171 928 773 | 118 212 940 | 64 497 107 |

Every nontrivial cycle has at least 10 781 274 odd steps (4.1), so `m = 13 421` is the largest
number of blocks for which the plain method says more. Simons and de Weger [2005] excluded all
cycles with `m ≤ 68` using Baker's theorem. For `m ≥ 2` there is no closed form for `n`, so the
integrality step of 4.2 does not transfer.

**The 2-adic size of the block starts** (`Collatz.MCycleTwoAdic`). Let `s_j` be the block starts
(odd elements preceded by an even one) and `e_j` the even element after each odd run. The product
identity is exactly `2^K / 3^k = ∏_j (1 + 1/s_j) / (1 + 1/e_j)`, so only the block starts need a
lower bound, not the minimum of the cycle. For odd `y`, `2 (T y + 1) = 3 (y + 1)`; multiplying over
all odd steps and cancelling the factors of consecutive odd elements around the cycle gives
`2^k ∏ (e_j + 1) = 3^k ∏ (s_j + 1)`, hence `2^k ∣ P = ∏ (s_j + 1)` (for `m = 1` this is
`n ≡ -1 mod 2^k` of 4.2). With `s_j ≥ N`, induction on the blocks gives
`N^(m-1) P ≤ (N + 1)^(m-1) (∏ s_j + N^(m-1))` (the product `∏ (1 + 1/s_j)` is largest when `m - 1`
of the `s_j` equal `N`), and with `P ≥ 2^k`:

    N^(m-1) 2^K (2^k - (N + 1)^(m-1)) ≤ (N + 1)^(m-1) 3^k 2^k      (mcycle_size_two_adic).

Once `2^k` is well above `(N + 1)^(m-1) M` (a lower bound on `k` from the plain argument with a
coarser pair), the Farey condition becomes `(1 + 1/N)^(m-1) < 1 + 1/M`: one block is free. Nothing
more follows from the 2-adic information: a block of length `L` only forces `s_j ≥ 2^L - 1`, and
`m - 1` blocks of length about `log₂ N` starting near `N` still cost about `1/N` each; refining with
the exact factor `1 + (1 - (2/3)^L)/s_j` (with `s_j + 1 = 2^L u`, `u` odd) lowers the worst cost
per block by 14% for `N = 1024` but only by `4 · 10^-4` for `N = 7.28 · 10^9` and `7 · 10^-5` for
`N = 2^40` (not used).
Without a verified range nothing is gained for `m ≥ 2`. Each row of the tables extends by one block:

| verified range | `m ≤` (was) | no nontrivial cycle with fewer odd steps than |
| --- | --- | --- |
| `n < 1024` (`Collatz` target) | 2 (1), 4 (3), 6 (5), 8 (7) | 1 636, 306, 253, 200 |
| `n < 7 281 311 744` (`CollatzBig.MCycleTwoAdic`) | 14, 39, 64, 89, 470 | 397 573 379, 171 928 773, 118 212 940, 64 497 107, 10 781 274 |
| `n < 2^40` (`CollatzBig.Cycle40TwoAdic`) | 7, 12, 117, 1968, 5786, 9604, 13422 | 137 528 045 312, 72 057 431 991, 6 586 818 670, 397 573 379, 171 928 773, 118 212 940, 64 497 107 |

### 4.4 Integer periodic points

A positive integer with `T^p n = n` that does not reach 1 is a Collatz cycle with exactly `p`
even steps, so `p ≥ 17 087 915` (`CollatzBig.Big40.kstepT_period_ge`, `natCast_periodic_ge`;
`p ≥ 301 994` from the range `434·2^24`, `CollatzBig.Ext.kstepT_period_ge`).

## 5. Density and stopping times

- **Terras–Everett.** The first `k` parities give a bijection between residues mod `2^k` and
  parity vectors (`parity_bijective`). Counting residues by the number `s` of odd steps,
  `∑ a^s b^(k-s) = (a+b)^k`, shows that the classes with `3^s ≥ 2^k` are a vanishing proportion;
  a class with `3^s < 2^k` descends for all `n ≥ 8^k`. Hence the exceptions to descent have
  density 0 (`almost_all_descend`, `density_not_descends`).
- **Exact distribution.** The integers with stopping time `≤ k` have density exactly
  `#goodSet k / 2^k` (`density_stopsBy`), where `goodSet k` consists of the residues whose
  coefficient `3^(s_j)/2^j` drops below 1 by step `k`. `#goodSet k` is computed for every `k` by a
  recursion over `s` evaluated in the kernel; e.g. `#goodSet 100 = 2^100 - 302560669500543257546172187`.
- **Theorem D.** Weighting residues by `θ^s (1-θ)^(k-s)` with `θ = log 2 / log 3` gives
  `#badSet k ≤ exp(k H(θ))`, `H` the binary entropy, so the density of stopping time `> k` is at
  most about `2^(-0.05 k)` (`density_tail_le`) [Lagarias 1985].
- **Coefficient stopping time conjecture** [Terras 1976]. If `n` has not dropped below itself
  within `j` steps then `2^j n^s ≤ (3n+1)^s` (`pow_two_le_of_no_descent`), the cycle inequality.
  It is refuted by `cycCheck2` for `n` above the verified range; below it, the verification bounds
  the stopping time by 1000, and `cycCheck2 (2^17)` handles `2^17 ≤ n`; smaller `n` are checked
  directly. Therefore, for `k < 301 994`, the `n ≥ 2` with stopping time `≤ k` are exactly the
  classes of `goodSet k` (`CollatzBig.Ext.stopsBy_iff_goodSet`); with `cycCheck3` and `N = 2^40`,
  for `k < 17 087 915` (`CollatzBig.Big40.stopsBy_iff_goodSet`).
- **Korec.** For `c > log 3 / log 4`, almost every `n` reaches a value below `n^c` (`korec`),
  via `T^t n < 2·3^s + (3/2)^t` for `2^t ≤ n < 2^(t+1)` and the second moment
  `∑_r (2 s(r) - t)^2 = t 2^t`.

## 6. Integers reaching 1 and long trajectories

- **Crandall-type bound.** Backwards from 1, every odd `m` prime to 3 has two exponents
  `3 ≤ a ≤ 8` whose predecessors `(2^a m - 1)/3` are again prime to 3; parent recovery from
  `3k + 1 = 2^a m` makes the tree injective, so at least `N^c / 2` integers `≤ N` reach 1, `c = log 2 / log 86 ≈ 0.1556` (`card_reachesOne_ge_rpow`; Crandall [1978] proved some `c > 0`).
- **Krasikov's exponent 3/7.** With all exponents `2 ≤ a ≤ 30` and constants `C_r` for the
  residues mod 27, induction on `x - m` gives `C_{m mod 27} (x/m)^{3/7} ≤ K · #(backward tree of
  m below x)`. The step needs one inequality per residue mod 81, checked by `decide +kernel` after
  replacing `(3/2^a)^{3/7}` by rational lower bounds verified through seventh powers.
  `Collatz/KrasikovGen.lean` proves the argument once for any modulus `M`, exponent `u/v` and integer
  weights `W_a ≤ 2^k (3/2^a)^{u/v}` (certified by `W_a^v 2^{au} ≤ 3^u 2^{kv}`). With constants mod
  `3^9` (19683 values packed into one natural number, 59049 inequalities checked in 27 kernel
  pieces) the exponent is `303/625 = 0.4848` (`card_reachesOne_ge_rpow_krasikov`). The best
  exponents of this scheme for the moduli `3^3, …, 3^9` are about 0.436, 0.450, 0.460, 0.470, 0.477,
  0.482, 0.485. `Collatz/KrasikovGen1.lean` adds the child `(2m - 1)/3 < m` with its full weight
  `(3/2)^{u/v}`; the induction then runs on `#(backward tree of m below x)`, which drops at every
  child `≤ x` since the child's tree misses `m`. Constants mod `3^h` now give the exponents of
  Krasikov–Lagarias' Table 2 (their `k = h + 1`); mod `3^10` (177147 inequalities, 81 kernel
  pieces) the exponent is `8417/10000 = 0.8417` (`card_reachesOne_ge_rpow_krasikov1`), matching
  their `0.84`. Mod `3^11` (`Collatz/KrasikovGen1H11.lean`; 531441 inequalities in 81 pieces over
  the 9 modules `Collatz/K1H11/P*.lean`, the constants in blocks found through a binary tree of
  definitions) it is `8531/10000 = 0.8531` (`card_reachesOne_ge_rpow_krasikov1_h11`), their `k = 12`,
  beyond their Table 2 (`k ≤ 11`). This is not a new record: the unrefereed repository
  `msharpe248/collatz` lists the same optimum `0.8531361` for `k = 12` and proves Lean bounds up to
  `0.8676` (`k = 14`; we rebuilt it and replayed it with leanchecker); Mazur's 2026 preprint states
  `0.90` with `native_decide` certificates. Details and sources: report, "Comparison with the
  literature".
- **Krasikov–Lagarias difference inequalities** [Krasikov–Lagarias 2003]. `Collatz/KrasikovKL.lean`
  works with their own system (the form `L^NT_k` without truncation) on the accelerated map: weights
  `w_i` on the residues `m = 3i + 2` mod `3^k`, and for a node `a ≡ 2 (mod 3)` the children `4a`
  (ratio `4^(-γ)`), `2(2a - 1)/3` when `a ≡ 2 (mod 9)` (ratio `(3/4)^γ`) and `(2a - 1)/3` when
  `a ≡ 8 (mod 9)` (ratio `(3/2)^γ`). The class of the second child is known only modulo `3^(k-1)`,
  so its weight is replaced by the least of its three lifts. Rows have at most two terms, against
  about ten for the Syracuse form above, and the exponents are those of the Syracuse form one level
  lower (`k = h + 1`). Soundness: `wt(a) (x/a)^γ ≤ K · #{n ≤ x reaching a under step}` for
  non-periodic `a ≡ 2 (mod 3)`, by strong induction on the number of predecessors (the two
  children's predecessor sets are disjoint subsets of that of `a` that miss `a`; for `x < 4a` the
  bound is trivial), applied to `a = 5`. Unlike the induction on time in Krasikov–Lagarias and in
  Mazur's 2026 Lean development, this needs no elimination of the advanced term, hence no second
  certificate. Mazur used the system at level 18 (`0.90`) with `native_decide`; here the rows are
  checked by `decide +kernel` (`Collatz/KLDefs.lean`, Mathlib-free; weights in blocks of 729
  numbers found through a binary tree of definitions; `scripts/krasikov_kl.py` computes the weights
  by power iteration, rounds them to integers and checks every row exactly before writing the
  modules). Level 14 (1594323 rows, 243 pieces in 9 modules, about 30 CPU-minutes) gives
  `2181/2500 = 0.8724` (`card_reachesOne_ge_rpow_kl14`, the optimum of the level is about
  `0.87245`); level 15 (4782969 rows, the separate library `CollatzKL`) gives `2203/2500 = 0.8812`
  (`card_reachesOne_ge_rpow_kl15`, optimum about `0.88125`). The same certificates give the bound
  for every target `t > 0` with `3 ∤ t`, as stated by Mazur (2026): `κ_t N^γ ≤ #{n ≤ N | the orbit
  of n passes through t}` for `N ≥ N_t` (`Collatz/KrasikovKLTarget.lean`; `card_reaches_ge_rpow_kl14`
  and `_kl15` for `step`, `card_reachesT_ge_rpow_kl14` and `_kl15` for the accelerated map `kstepT`,
  which is Mazur's `T`). The induction is started at a node `a = 2^s t` with `a ≡ 2 (mod 3)`, `a`
  not periodic and `a ≡ 5 (mod 3^k)` (so `a` has the weight of `5`, the only weight known to be
  positive; such `s` exists because `4` has order `3^(k-1)` mod `3^k`). Cycles need no
  exclusion: if `t` is not periodic neither is any `2^m t`, and if `t` is periodic (the cycle
  `{1, 2, 4}` or a hypothetical other cycle) its orbit is bounded by some `B`, while a periodic
  point above `t` would lie on the orbit of `t`, so `2^B t` is not periodic. Only `pred(a) ⊆
  pred(t)` is used, and a `step`-orbit through `a ≡ 2 (mod 3)` is also a `kstepT`-orbit through it.  The level-15 check modules take about 6.5 minutes and 1.2 GB each (about 1 CPU-hour in all; about 0.7 ms per row). The estimated optima of
  the next levels are about `0.8893` (16), `0.8966` (17) and `0.9032` (18); the kernel cost grows by
  a factor of about 3 per level. Levels 16 and 18 were checked on GitHub Actions only
  (`.github/workflows/kl.yml`, which regenerates the certificate deterministically, checks the
  piece modules on several runners and proves `card_reachesOne_ge_rpow_kl<K>` against a hand-written
  statement in `Collatz/KLClaims.lean`; nothing generated is committed): level 16 gives
  `2223/2500 = 0.8892` (run 48503860307, 5 CPU-hours of piece checks), level 18 (129 140 163 rows,
  729 piece modules) gives `903/1000 = 0.903` (`KLClaims.kl18_903_1000`; run 48551160272, 26 jobs,
  1 h 52 min, 17.1 runner-hours), with the axioms `propext`, `Classical.choice`, `Quot.sound` only.
  Mazur states `0.90` at level 18 with `native_decide`; the `0.8676` of `msharpe248/collatz`
  (commit `ec8174b`) we rebuilt from source and replayed with leanchecker, with the same three axioms.
- **Long trajectories** [Applegate–Lagarias 2003]. A potential `h` on the residues mod 243 with
  `h(a) + 2 ≤ h(a') + 5·[odd move]` for some backward move from every residue mod 729
  prime to 3 gives, for
  every `L`, an `n` with total stopping time exactly `L + 2` and at least `(2L - 13)/5` odd steps,
  hence `σ(n) ≥ 3.94 log n - c` for infinitely many `n` (`long_stopping_log`). The same argument with
  the modulus as a parameter (`Collatz/LongStopGen.lean`) and a potential mod `3^10` with ratio
  `9/20`, packed into one natural number and checked in 27 kernel pieces, gives `γ ≈ 5.03`
  (`long_stopping_log_ten`). Mod `3^12` with ratio `6/13` the table has 531441 entries; a single
  literal of that size elaborates in quadratic time (minutes), so it is stored in 81 pieces and the
  check is split over 40 generated modules (about 5 CPU-minutes), giving `γ ≈ 5.38`
  (`long_stopping_log_twelve`). A check that visits each source residue once for its three lifts
  and groups lookups into runs inside one table piece (so the piece is a literal the kernel
  evaluates once) is about 15 times faster; mod `3^15` with ratio `9/19` (14348907 residues, 120
  chunks, about 10 CPU-minutes) it gives `γ ≈ 5.789` (`long_stopping_log_fifteen`). Applegate and
  Lagarias' prefix-code certificates have sizes comparable to these tables (8.0M codewords for
  `8/17`, 16.7M for `9/19`, 351M for `14/29`); the one-step potential mod `3^J` reaches about
  `0.4773` at `J = 16`, so `γ ≈ 6` would need `J ≈ 18`. The published
  constant is 6.14316, with a certificate of about 350 million codewords (trees of depth ≤ 60).
  Section 7 replaces the stored potential by Applegate and Lagarias' own search, re-run in the
  kernel, which gives `γ ≈ 5.82` (ratio 28/59), the paper's `γ ≈ 6.14316` (ratio 14/29) and, at
  ratio 1/2, Amano's `γ₀ = 2/log(4/3) ≈ 6.95212`.

## 7. The Applegate–Lagarias search in the kernel

### 7.1 Statements

Applegate and Lagarias [2003] cover the `3`-adic units by a ternary prefix code of residue
classes, each with a backward path of ratio `≥ P/Q` (odd steps per step). Instead of storing such
a certificate, `Collatz/LSA/Basic.lean` (no Mathlib) defines a Boolean checker that re-runs the
search for one class in the kernel: `chunk P Q F r0 js Ts` treats the class with `3`-adic digits
`r0 :: js` (`r0 ∈ {1, 2}`), keeps a frontier of backward-tree nodes, and closes a child class as
soon as one odd child reaches ratio `P/Q`; `Ts` are per-level bands (entries with a larger deficit
are dropped) and `F` is the chain fuel. `Collatz/LongStopAL.lean` proves it sound:

```lean
def Covered (P Q r M : ℕ) : Prop :=
  ∀ a, a % M = r → ∃ n k, 0 < k ∧ kstepT^[k] n = a ∧ n % 3 ≠ 0 ∧ P * k ≤ Q * oddCount k n

theorem chunk_sound' {P Q F r0 : ℕ} {js Ts : List ℕ} (hr0 : r0 = 1 ∨ r0 = 2)
    (hjs : js.all (fun j => Nat.blt j 3) = true) (h : chunk P Q F r0 js Ts = true) :
    Covered P Q (cls r0 3 js).1 (cls r0 3 js).2
lemma covered_split {P Q r M : ℕ} (h0 : Covered P Q r (3 * M)) (h1 : Covered P Q (r + M) (3 * M))
    (h2 : Covered P Q (r + 2 * M) (3 * M)) : Covered P Q r M
theorem units_of_covered {P Q : ℕ} (h1 : Covered P Q 1 3) (h2 : Covered P Q 2 3) :
    ∀ a, a % 3 ≠ 0 → ∃ n k, 0 < k ∧ kstepT^[k] n = a ∧ n % 3 ≠ 0 ∧ P * k ≤ Q * oddCount k n
theorem long_stopping_AL {P Q : ℕ}
    (hc : ∀ a, a % 3 ≠ 0 → ∃ n k, 0 < k ∧ kstepT^[k] n = a ∧ n % 3 ≠ 0 ∧ P * k ≤ Q * oddCount k n)
    (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧ (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
      Q * Real.log n - 2 * P * Real.log 3 ≤ (Q * Real.log 2 - P * Real.log 3) * (L + 2 : ℕ)
```

`cls r0 3 js` is the class reached from `r0 mod 3` along the digits `js`. The bands and the fuel
only steer the search: `chunk_sound` holds for all hints, so a wrong hint makes a `decide +kernel`
fail, never succeed. `long_stopping_AL` gives infinitely many `n` with total stopping time
`σ(n) ≥ γ log n - c`, `γ = 1/(log 2 - (P/Q) log 3)`. A small instance is in the library
(`long_stopping_AL_25`, ratio `2/5`, two chunks, `γ ≈ 3.94`). For `P/Q = 28/59` the generated
module `Final.lean` (outside the Lake build, see 7.2) proves

```lean
theorem Collatz.LSA.long_stopping_AL_28_59 (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧
    kstepT^[L + 2] n = 1 ∧ (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    (59 : ℕ) * Real.log n - 2 * (28 : ℕ) * Real.log 3 ≤
      ((59 : ℕ) * Real.log 2 - (28 : ℕ) * Real.log 3) * (L + 2 : ℕ)
```

with `γ = 1/(log 2 - (28/59) log 3) ≈ 5.8217`, by `long_stopping_AL (units_of_covered c_1_1 c_1_2)`,
followed by a `#guard_msgs` audit showing only `propext`, `Classical.choice` and `Quot.sound`.

**Paper form.** Applegate and Lagarias count `σ∞(n)` in iterations of `T` and state
`σ∞(n) > 6.14316 log n` (strict, natural log, no additive constant) for infinitely many `n`.
`long_stopping_AL` loses the constant `2Pγ log 3 / Q` because the chain ends with the two even
steps `4 → 2 → 1`. `Collatz/LongStopALCor.lean` instead runs the backward chain from `31`
(`σ_T(31) = 67`, 39 odd steps, checked by `decide +kernel`): `3^s n ≤ 2^L · 31` with `P L ≤ Q s`
gives `γ log n ≤ L + γ log 31 < L + 67 = σ_T(n)` as soon as `γ log 31 < 67`, and in standard steps
(`σ = σ_T + odd steps`, `IsTotalStopT.toC`) `γ_C log n < σ(n)` as soon as `γ_C log 31 < 106`. Both
side conditions follow from `0 < Q`, `2P ≤ Q`:

```lean
def ALCover (P Q : ℕ) : Prop :=
  ∀ a, a % 3 ≠ 0 → ∃ n k, 0 < k ∧ kstepT^[k] n = a ∧ n % 3 ≠ 0 ∧ P * k ≤ Q * oddCount k n
def IsTotalStopT (n t : ℕ) : Prop := kstepT^[t] n = 1 ∧ ∀ i < t, kstepT^[i] n ≠ 1
def IsTotalStop (n t : ℕ) : Prop := step^[t] n = 1 ∧ ∀ i < t, step^[i] n ≠ 1
noncomputable def alGamma (P Q : ℕ) : ℝ := Q / (Q * Real.log 2 - P * Real.log 3)
noncomputable def alGammaC (P Q : ℕ) : ℝ := (P + Q) / (Q * Real.log 2 - P * Real.log 3)

theorem al_paper {P Q : ℕ} (hc : ALCover P Q) (hQ : 0 < Q) (h : 2 * P ≤ Q) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ alGamma P Q * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ alGammaC P Q * Real.log n < t}.Infinite
theorem al_paper_14_29 (hc : ALCover 14 29) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 6.14316 * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 9.10882 * Real.log n < t}.Infinite
theorem al_paper_1_2 (hc : ALCover 1 2) :
    {n : ℕ | ∃ t, IsTotalStopT n t ∧ 2 / Real.log (4 / 3) * Real.log n < t}.Infinite ∧
      {n : ℕ | ∃ t, IsTotalStop n t ∧ 3 / Real.log (4 / 3) * Real.log n < t}.Infinite
```

(`al_paper_T`, `al_paper_C` take the side conditions directly; `al_paper_1_2` keeps the exact
constants `γ(1/2) = 2/log(4/3)` and `γ_C(1/2) = 3/log(4/3)` (`alGamma_1_2`, `alGammaC_1_2`), with
`6.95211 ≤ γ(1/2)` and `10.42817 ≤ γ_C(1/2)` as `alGamma_1_2_ge`, `alGammaC_1_2_ge`; `al_paper_15_31` gives `6.18962` and
`9.18460`, `al_paper_28_59` gives `5.82167` and `8.58450`; note `γ(15/31) = 6.1896283…`, so
`6.18963` would be false.) The numeric bounds `6.14316 ≤ γ(14/29)` etc. use `Real.log_two_lt_d9`
and `Real.log_three_gt_d9` (the `14/29` margin is about `8·10^-6` in `Q - c D`). `gen_al.py` emits
`long_stopping_AL_<P>_<Q>_paper := al_paper (units_of_covered c_1_1 c_1_2) ..` in every `Final`
with `0 < Q` and `2P ≤ Q` (all ratios run so far; for `1/2 < P/Q` nothing extra is emitted, although
`al_paper_T` would still apply while `γ log 31 < 67`) (plus `_paper_num` from `al_paper_<P>_<Q>` for the ratios with a hand-written claim, 28/59 to 26/53 and 1/2), each with its own
`#guard_msgs` audit, after the unchanged `long_stopping_AL_<P>_<Q>`; the `4/9` tree was assembled
end to end with it locally. The library instance `al_paper_25` applies it to the `2/5` covering.

**Checker version 2.** `Collatz/LSA/V2.lean` (also Mathlib-free) runs exactly the same search, in
the same entry order, so the same trees and hints work unchanged. It is written for the kernel's
evaluator: only raw recursors (no `cond`, `&&`, `||` or `match` auxiliaries), a dedicated frontier
list type `EL` instead of lists of triples, the `2`/`8 mod 9` alternation of the even chain carried
as a `Bool` instead of recomputed residues, and the closure test only at the first node of a chain
(deficits grow along it). `Collatz/LongStopAL2.lean` proves `V2.chunk_sound` and `V2.chunk_sound'`
with the same `Covered` conclusion as version 1, so the assembly (`covered_split`,
`units_of_covered`, `long_stopping_AL`) is shared. On the same modules (`lean -o`) the kernel checks
version 2 2.6–3.0 times faster (e.g. one `14/29` shard of 330: 4715 s → 1657 s) with about 35% less
peak memory. `gen_al.py` and `al.yml` use version 2 by default; the `28/59` check of 7.3 and the
`14/29` chunk runs used version 1, which `--checker 1` still regenerates byte for byte.

**Checker version 3.** About 93% of the version 2 work extends frontier entries that never lead
to a closure. `Collatz/LSA/V3.lean` is given a certificate per leaf: at every edge (class, child
digit) a bit mask selecting the frontier entries to extend (`sel`), with a cover tree
`CT = leaf | node m0 m1 m2 c0 c1 c2` below the descent and one mask per descent digit; the
extension is version 2's `ext` on the selected sublist. Every frontier entry is a valid fact on its
own, so a sublist of a valid frontier is valid (`sel_ok`), and `Collatz/LongStopAL3.lean` proves
`V3.chunk_sound` with the same `Covered` conclusion; any certificate is sound, a wrong one makes the
check fail. `scripts/al_cert.c P Q H` computes the certificates from the version 2 search
(closer selection rule `H`; `al.yml` uses `H = 2`), deterministically. The generated modules use
`V3.chunkN`, which takes the certificate encoded as one natural number (fields of
bit-length-prefixed values, decoded in the kernel) and reduces to `V3.chunk`
(`V3.chunkN_sound'`): as `CT` terms the certificates take about 14 kB per leaf in an `.olean`, as one
number about 3 kB. On 72 sampled `15/31` modules `lean -o` takes about
`0.4 s + 1.4·10^-5 s · (v3steps + 2·scan)` per module (Ryzen 9 9950X, 12 parallel processes),
where `v3steps` is the work on the selected entries and `scan` the number of mask bits read. With
`CT` certificates version 3 was 7.4 times faster than version 2 on a `15/31` shard (1/350) and 7.25
times on `28/59` samples; the number encoding adds about 10% (same 72 modules: 1178 s → 1302 s).

The statements of the generated theorems come from a template in `gen_al.py`. To avoid having to
read generated code, `Collatz/LSA/Claims.lean` states the numeric paper forms by hand, with only
`kstepT`, `step`, `Real.log` and `Set.Infinite`: `Claims.PaperNum a b` says that infinitely many
`n` have total stopping time `> a log n` in `T`-steps and infinitely many have `> b log n` in
standard steps, and `Claims.paperNum_<P>_<Q>` fixes the constants of each ratio (28/59, 14/29,
15/31, 31/64, 20/41, 22/45, 24/49, 26/53; for 1/2 `Claims.paperNum_1_2` with
`2 / Real.log (4 / 3)` and `3 / Real.log (4 / 3)`). After `Final`, `scripts/al_build.sh` compiles a check file from a fixed
template, `theorem claim_check : Claims.paperNum_P_Q := long_stopping_AL_P_Q_paper_num`, with its
own axiom audit; `Collatz/LongStopALCor.lean` checks the same for `al_paper_<P>_<Q>`. The check
was tested to reject a wrong constant and a `sorry`.

### 7.2 Pipeline

1. **Search.** `scripts/al_vec.c` in `TREE` mode
   (`TREE="W0 mmax" [OFFSET=o] ./al_vec P Q D split Lmax Tbig sample`) runs the search outside
   the kernel. The non-closed classes at level `split` are the parallel tasks (every `sample`-th
   from `OFFSET`). For each class, stage 1 is a full search with band `Tbig` that records the
   deficits of the chosen closing paths (the hints), and stage 2 mirrors the kernel check with these
   hints and counts its steps; a class whose stage-2 work exceeds `W0` is split into its three
   children, down to level `mmax`. The output is the prefix tree: `S r m` for a split class and
   `L r m ok work T_1,…` for a leaf, followed by a `# done` line with the totals and the number of
   failures. The committed trees use `W0 = 10^5`. For large trees (`1/2`) the setting is
   `W0 = 10^6` (`TREE="1000000 40"`): on regions of `24/49` and `26/53` (1 210 level-12 roots) cut
   again exactly at `W0 = 10^6`, the number of leaves fell to 16–17%, the kernel time changed by
   −7% to +5% (checkers 4 and 5), and the oleans (all parts) shrank to 0.34–0.71 times.
2. **Generation.** `scripts/gen_al.py [--checker 1|2] TREE P Q OUT TAG [BUDGET] [FANIN]` checks that the tree is a
   complete ternary prefix tree over `1, 2 mod 3` with no failed leaf and writes, deterministically,
   Mathlib-free chunk modules `K<i>` (one `decide +kernel` theorem per leaf, consecutive subtrees
   packed up to `BUDGET` estimated kernel steps per module, default `2·10^6`), assembly modules
   `A<i>` (leaves converted by `chunk_sound'`, inner nodes combined by `covered_split`, at most
   `FANIN` imports per module, 1000 in the workflow), `Final.lean`, and `modules.txt` with the
   estimated work of every module. With `--checker 2` (default) the chunk theorems are about
   `V2.chunk` and the assembly imports `Collatz.LongStopAL2`; `--checker 1` emits the version 1
   modules (`chunk`, `Collatz.LongStopAL`). With `--checker 3` (`V3.chunkN`,
   `Collatz.LongStopAL3`) blocks and modules are packed by the version 3 cost
   `v3steps + 2·scan` of every leaf (`--costs`, the output of `al_cert P Q H cost`), so `BUDGET` is
   in these units, and an assembly module holds at most 25 000 classes. The packing depends only
   on the tree and the costs: `--costs` alone writes the assembly and `modules.txt`,
   `--leaves LIST` prints the tree lines of the leaves of the chunk modules in `LIST`, and
   `--only LIST --cert CERT` writes just these chunk modules.
   These forms hold the whole tree in memory (`24/49`, 13.5 million leaves: 5.4 GB for checker 4,
   10.3 GB for checker 5; `al_cert` 5.4–10.1 GB), which cannot work for `1/2` (about `3·10^7`
   leaves at `W0 = 10^6`, `1.9·10^8` at `10^5`) on a 16 GB runner. The streaming generation writes
   the same files byte for byte with memory independent of the number of leaves: `--sort` puts the
   tree into depth-first preorder (GNU sort with bounded memory, zstd), `--plan NSHARDS MODCOST
   SHARDDIR` streams the sorted tree and its costs three times and writes the assembly modules,
   `Final.lean`, `modules.txt` and, per shard, the tree lines of its chunk modules
   (`sh-<shard>.txt.gz`, the same assignment as `al_build.sh`), and `--shard` writes the chunk
   modules of one shard file; `al_cert` processes leaves in batches of 65 536. Measured on the full
   `24/49` tree (4 shards, `kanon`): `--plan` 0.73 GB (checker 5) and 0.40 GB (checker 4) peak
   memory instead of 10.3 GB and 5.4 GB, `--shard` 24 MB (checker 5) and 96 MB (checker 4) instead of
   7.1–8.1 GB for `--only`, `al_cert` on a shard file 135–265 MB instead of 5.4–10.1 GB. The output
   was compared file by file with the whole-tree path: identical on `4/9` and `28/59` for checkers
   1–5 (both forms; several budgets, fan-ins and shard counts) and on `24/49` for checker 5
   (module form, 17 810 files) and checker 4 (module and classic form, 72 924 files each).
3. **Sharded check.** `.github/workflows/al.yml` (inputs `p q shards first count assemble runs
   budget checker asm_shards`, `checker` default `5`) regenerates the modules from the committed
   tree `data/al/tree-P-Q.txt.xz` and checks the `K` modules on parallel runners with
   `scripts/al_build.sh` (`lean -o`, four processes per runner). Its jobs stream the tree: `tree`
   sorts it (`gen_al.py --sort`), `costs` (checkers 3–5; one job per 2·10^6 leaves, at most 64) runs
   `al_cert` over ranges of the sorted leaves, `generate` runs `--plan` and uploads the assembly
   (`gen`), `plan` (`modules.txt`, `Final.lean`) and the shard files in 16 artifacts `sh-<shard mod
   16>`, and each `chunks` job checks that its shard file holds exactly the modules that the
   assignment gives it, computes the certificates of its leaves and writes its modules. Modules are
   assigned to shards deterministically (`scripts/al_shard.py`): in `modules.txt` order (the
   depth-first order of the tree) they are cut into contiguous ranges of about equal weight, the
   estimated steps plus `10^6` per module (`3·10^4` cost units for checkers 3–5). (Until 2026-12-06
   a longest-processing-time rule was used; it balances equally well, but scatters the modules of a
   subtree over all shards, see below.) For checker 3 the certificates of the whole tree are too
   large to pass around (about 3.6 GB of module text for `15/31`): before the plan only the costs
   are computed (about 4 min on 4 threads for `15/31`), and each chunk job builds `al_cert` again,
   computes the certificates of the leaves of its own modules and writes these modules before
   computing its cache key (`al-v3-…`, over `V2.lean`, `V3.lean` and the module sources). A run
   checks shards `first … first+count-1` of a fixed partition (at most 256 jobs per run), so a large
   check is split over several runs; the shard oleans are kept as artifacts for 30 days. The
   per-shard `actions/cache` entries only save re-checking a shard; GitHub keeps at most 10 GB of
   caches per repository (the 16 shards of `15/31` with checker 3 are about 9.1 GB), so they may be
   evicted, and the assembly never relies on them. All runs of a split check must be dispatched from
   the same commit: Lean does not re-check imported theorems, so a chunk olean checked against
   another version of the checker would be trusted under this one. Each shard artifact therefore
   carries `checker-<shard>.txt` (checker version and a hash of `lean-toolchain` and the checker
   sources), and the assembly stops unless every shard has one equal to its own.
   Artifact downloads count against the account's egress limit. Until 2026-12-06 every assembly
   job (each `assemble1` job and the final one) downloaded all `al-*` artifacts: 25 × 28.2 GB for
   the `26/53` assembly (checker 4, classic form, 160 shards, 24 `assemble1` jobs), which failed
   with `HTTP 503: Egress is over the account limit` (and once with a transient HTTP 502) before a
   third attempt passed. Now a chunk job also uploads its marker and `sums-<shard>.txt` alone
   (`alm-<shard>`, a few kB), a `marks` job joins them into one artifact `al-marks` per run, and
   `scripts/al_asm_check.sh` downloads, per run listed (the current one and `runs`, artifact lists
   from the REST API), `al-marks`, checks the marker of every shard, finds the shards holding the
   `K` modules the job reads (`scripts/al_shard.py NEED`) from the sums files and downloads only
   their `al-<shard>` artifacts (each download retried up to 6 times with a growing pause). The
   `assemble1` jobs get contiguous ranges of the bottom assembly modules (by classes), and an
   assembly module covers a subtree, so a job reads the `K` oleans of about `shards/asm_shards + 1`
   shards: on the `26/53` plan 5–9 (mean 7.6) of 160 shards per job instead of all 160. In module
   form the final job reads no `K` olean at all (item 5) and downloads only `al-marks` and the
   `asm-*` artifacts, which now hold only the exported `A` oleans (the other parts, for the replay,
   are uploaded as `asmx-*`); in classic form `Final` loads every olean below it, so the final job
   still downloads all `al-*`. A run without `al-marks` or `alm-*` (from an earlier `al.yml`) is
   downloaded whole, as before. A needed `K` module missing from every sums file or from its
   shard's artifact, or a missing shard artifact, stops the job; `assemble1` has `fail-fast` off,
   so the other jobs finish and a failed one can be re-run alone.
4. **Assembly.** The last run (`assemble` on, `runs` = the ids of the earlier runs, the same
   `checker` as theirs) builds the library up to `Collatz.LongStopAL` and `Collatz.LongStopAL2`
   (and `Collatz.LongStopAL3` for checker 3), downloads the shard oleans it reads (item 3), checks
   their checker markers and the free disk space, compiles the `A` modules and `Final` in
   dependency order and runs the axiom audit. The `A` oleans (about 1.9 kB per class) stay on disk with the `K` oleans
   until `Final`: for `15/31` about 9.2 GB plus 9.1 GB, next to about 12.7 GB of toolchain, Mathlib
   and generated sources, more than the 14 GB free on a runner. For checker 3 the job therefore
   removes unused runner software and, when the runner's second disk `/mnt` has more room than `/`,
   puts `out/` there; it prints `df` before and after, and it stops before compiling if the free
   space is less than 2.5 kB per class plus 1 GiB. Disk turned out not to be the binding limit
   (the runners of the checker 3 runs of `4/9` and `28/59` had 112 GB free on `/`); memory is.
   Lean's import reads every imported olean fully and touches essentially every page, so the
   resident set of a module is about the size of all oleans it imports. For `15/31` the `K`
   oleans are 8.85 GB, the `A` oleans 8.5 GB and Mathlib about 5.8 GB; the upper assembly modules
   and `Final` import nearly all of it and peaked at 24–25 GB RSS (bottom-level modules up to
   8.75 GB each, 6.3 GB for a 1-class module), measured on a local machine. Under a 14 GB cgroup
   cap without swap `Final` did not finish in 20 min, after re-reading 1.2 TiB from disk. A GitHub
   runner has 16 GB of RAM and 4 vCPUs, so the `15/31` assembly cannot run there in this format:
   the GitHub assembly run 46267551598 was cancelled by the 350 min job limit while still in the
   bottom level, and the assembly was run locally instead (`data/al/PROVENANCE.md`). Only about
   450 B per leaf of the `K` oleans is the certificate; most of the rest is the elaborated
   `List ℕ` literals in the chunk theorem statements, duplicated in the `A` proof terms. A more
   compact chunk statement (checker 4, `Collatz/LSA/V4.lean`) computes the digit lists from a
   class and packs the bands into one number, so the `A` modules contain only `ok_sound` applied
   to the chunk theorems; on `28/59` the `K` oleans shrank from 390 MB to 166 MB and the `A`
   oleans from 374 MB to 18 MB, at about 19% more kernel time. With it the `14/29` assembly runs
   on a runner (run 46343478655).
   Checker 5 (`Collatz/LSA/V5.lean`, soundness `V5.ok_sound` in `Collatz/LongStopAL5.lean`)
   reads each leaf's certificate as one bit stream in continuation-passing style: a class's
   frontier holds only the entries used below it, and per processed entry the stream says which
   nodes of its even chain give a child (no bands, no masks over a longer list, no decoding of
   fields). The certificates come from `scripts/al_cert.c` (modes `x7`, `x7cost`, the same needed
   entries as checker 3); the statement is `V5.Ok P Q r m` for one leaf (grouping leaves slows the
   kernel). On 49 sampled `28/59` chunk modules, each run together with its checker 4 twin (the
   same leaves), checker 5 took 0.43 times the kernel time and 0.46 times the `lean -o` time, at
   about 530 MB instead of 790 MB peak RSS, with about 1.7 times the `K` olean size. In `al.yml`
   it is `checker = 5`, the default (cost jobs `al_cert … x7cost`, chunk jobs `al_cert … x7`,
   default budget `3400000`, marker `v5`/`v5m`). The cost `1.33 ent + 0.92 nodes` per leaf was
   fitted on `28/59`. On coarser leaves it underestimates checker 5: on the `24/49` and `26/53`
   regions of item 1 (each module compiled in one interleaved queue with its checker 4 twin of the same
   leaves, 756 modules, all passed), checker 5 took 0.49–0.50 (`W0 = 10^5`) and 0.52–0.55
   (`W0 = 10^6`) times the kernel time of checker 4, so 1.11–1.12 and 1.21–1.26 times as long per
   cost unit. The default budget is therefore `3.4·10^6 ≈ 4·10^6 / 1.18` (the coefficients were not
   refitted: the measurements give module totals, not entries and chain nodes separately, and a
   common factor is the same as a budget change). On these regions checker 5 needed at most
   0.86 GB per `lean -o` (checker 4: 2.1 GB at `W0 = 10^6`); an `A` module took 9.3 s + 4.0 ms per
   class at 5.4–5.7 GB, and `Final` 5.4 GB.
5. **Module form.** `gen_al.py --form module` (the default; `--form classic` writes the earlier
   files byte for byte, and `AL_FORM` in `al.yml` selects the form) writes every generated file as
   a Lean `module`: library imports are `public`, the generated modules are imported privately, and
   the theorems are public, so a statement is in the exported part `M.olean` and its proof only in
   `M.olean.private`. Its library closure (22 files, from `Collatz.Defs` to `Collatz.LongStopALCor`)
   was converted mechanically by `scripts/lean_modularize.py` (`module`, `public import`, the whole
   file in `@[expose] public section`). An `A` module imports its `K` modules privately, so `Final`,
   which imports the `A` modules, and the claim check open no `K` olean at all; Lean still reports
   the axioms of the `K` proofs, from the axiom lists it stores per declaration in each olean. A
   chunk job uploads the exported `K*.olean` with its marker (`v4m …`) and `sums-<shard>.txt`
   (sha256 of all parts) as `al-<shard>`, and `.olean.server`, `.olean.private`, `.ir`, `.ir.sig` as
   `alx-<shard>`; the assembly jobs download only the `al-*` they need (item 3), check the hashes
   and compile every `A` module, `Final` and the claim check with `lean --setup` naming only the
   exported part of each generated import (`scripts/al_build.sh`). The replay (`scripts/al_replay.sh`) needs all parts:
   it refuses unless every module has `.olean`, `.olean.server` and `.olean.private` and the hashes
   match, runs `leanchecker` on every `K` and `A` module, and `alcheck` (`scripts/ALCheck.lean`) on
   every module: the exported part must be a weakening of the private part (a theorem exported as
   an axiom of the same type, everything else identical), the private part may hold only safe
   theorems and definitions, `Final` and the claim check are replayed against the exported parts of
   their imports, and the axioms are collected from the proof terms (stopping at other generated
   modules, which are audited themselves; library constants use the lists stored by the local
   build). Lean's `#print axioms`, and so the `#guard_msgs` audits, read the axiom lists stored in
   the imported oleans in classic form too: a chunk olean with a `sorry` proof whose stored list
   omits `sorryAx` passed `leanchecker` and the audits of `Final` in a test, and `alcheck` rejected
   it. On `28/59` (one process at a time, local machine) the module form compiled `Final` in 1.8 s
   with 4.6 GB peak memory instead of 2.3 s and 7.4 GB, the `A` modules with 4.6–4.8 GB instead of
   7.2–7.4 GB; `Final` opened no `K` olean, and the assembly read 17.6 MB of exported `K` oleans
   instead of 166 MB (the private parts are 143 MB).
   The first version of `alcheck` took the stored list of a library constant from whichever imported
   olean stored one last, so a generated olean could store an entry for a constant of another
   module (`sorryAx ↦ []`) and hide a `sorry` in a module that imports it. Now it uses only the list
   stored by the module that defines the constant, counts an imported axiom as itself (in module
   form, where imports are loaded at the exported level and a library theorem appears as an axiom
   of the same type, unless the list of its own module shows such a theorem: Lean stores `[a]` for
   an axiom `a` and the proof's axioms for a theorem), and prints the axioms it found (`axioms=` on
   its `OK` lines). Negative tests on `4/9` in module form (checkers 4 and 5, oleans of an emulated
   `al.yml` run): a `K` proof replaced by `sorryAx` with the stored lists kept, a new axiom in a `K`
   module, an `A` proof replaced by `sorryAx`, and the last together with the entry `sorryAx ↦ []`
   stored in the imported `K` module all passed `leanchecker` and the `#guard_msgs` audits of a
   recompiled `Final`; `alcheck` rejected every one (the earlier version accepted the last), and
   `al_replay.sh` failed. Retroactively, the corrected `alcheck` (classic form) audited the oleans
   that GitHub produced for the checker 4 runs of all eight ratios from `4/9` to `24/49` (every `K`
   and `A` module, `Final` compiled from the run's `Final.lean`, and the claim check: 153 799
   modules, artifact digests checked): every module passed, and the union of the axioms found is
   exactly `propext`, `Classical.choice`, `Quot.sound` for each ratio (`data/al/PROVENANCE.md`).
6. **Ratio `1/2`.** `al_gpu` now splits a task that does not fit the GPU (its summary pool or
   arena) into the tasks of its children one level deeper, which run on the GPU and are split again
   if needed; before, such a task ran on the one-thread CPU reference, which took hours for some
   `1/2` tasks. A long task is stopped and split when half the blocks are idle (`GPU_SLOW_MS`),
   summaries can stop at a level (`GPU_SUMM_M`), and the classes above `split` are computed in
   parallel (`al_vec`'s serial top took about an hour at `split = 16`); the output lines are
   unchanged. Pilot on the RTX 3080 of `kanon` (`S2CAP=1 TREE="1000000 40" al_gpu 1 2 76 16 40 14
   200`: every 200th of the 2 109 941 level-16 tasks, offsets 0 and 100, and the 50 heaviest tasks
   separately): no failure, no CPU fallback, every leaf's work reproduced by `al_cert`. Scaled to
   all tasks (estimates; sampling error about ±3.5%): `2.9–3.0·10^7` leaves below level 16 plus
   695 831 above (exact), `1.06–1.11·10^13` kernel steps, checker 5 cost `3.3–3.4·10^11` (checker 4:
   `8.4–8.7·10^11`); the 50 heaviest tasks add about 0.1% of the kernel steps. The GPU time of a
   1/200 sample was 283–441 s, so the tree takes about 16–25 GPU-hours on that card (estimate; the
   samples' wall time, 905–1 619 s with 3 host threads, is dominated by host-side work). The
   `24/49` check took 202.9 runner-hours for `1.07·10^11` checker 4 units (6.8 µs per unit and
   runner); at 1.21–1.26 times that per checker 5 unit (item 4), the chunk jobs of `1/2` would take
   about 750–820 runner-hours with about `10^5` chunk modules at the default budget (estimate).
   The full tree (7.3) has 30 809 812 leaves, `1.10·10^13` kernel steps and checker 5 cost
   `3.39·10^11`, inside these ranges; it took 15.7 GPU-hours. Its check needed 134 512 chunk
   modules and 386.9 + 378.9 = 765.8 runner-hours of chunk jobs.

The measured rate on GitHub-hosted runners is about `1.9·10^8` kernel steps per runner-hour with
checker version 1; version 2 is about 2.8 times faster.

### 7.3 Results

| ratio | `γ` | leaves | chunk modules | kernel steps | GitHub runs |
| --- | --- | --- | --- | --- | --- |
| `4/9` | 4.88 | 188 | 3 | `4.6·10^6` | 46017604665; split-run test 46027927934 + 46028063910 |
| `28/59` | 5.82 | 132 636 | 2903 | `4.28·10^9` | 46032421992 + 46032440828 (chunks), 46043134239 (assembly) |
| `14/29` | 6.14316 | 3 016 916 | 67 094 (checker 1); 10 526 (checker 4) | `9.96·10^10` | 46083436083 + 46083447454 + 46203061226 (chunks), 46217598205 (assembly); checker 4: 46343478655 (one run) |
| `15/31` | 6.18963 | 3 204 682 | 11 105 (checkers 3 and 4) | `1.05·10^11` (v2 estimate) | 46254585172 (checker 3 chunks; assembly on a local machine); checker 4: 46424372631 (one run) |
| `31/64` | 6.21092 | 3 268 316 | 11 383 (checker 4) | `1.08·10^11` (v2 estimate) | 46359274933 (chunks and assembly); 46379224610 (re-assembly with `_paper_num`) |
| `20/41` | 6.35976 | 4 308 246 | 16 545 (checker 4) | `1.53·10^11` (v2 estimate) | 46384851014 (chunks and assembly) |
| `22/45` | 6.40829 | 6 770 962 | 29 982 (checker 4) | `2.51·10^11` (v2 estimate) | 46489185494 (chunks and assembly) |
| `24/49` | 6.44948 | 13 490 116 | 72 486 (checker 4) | `5.26·10^11` (v2 estimate) | 46589969677 (chunks and assembly) |
| `26/53` | 6.48486 | 31 622 880 | 181 281 (checker 4) | `1.29·10^12` (v2 estimate) | 47272232527 + 47359207703 (chunks), 47613383306 (assembly; claim check local) |
| `1/2` | 6.95212 | 30 809 812 | 134 512 (checker 5) | `1.10·10^13` (v2 estimate) | 48227102896 (chunks), 48613920585 (chunks and assembly) |

The GitHub runs of the first three rows used checker version 1; `15/31` used checker version 3. With version 2, the `4/9` chunk modules took
23.7 s instead of 78.8 s, and the full `28/59` check (2903 chunk modules, assembly, axiom audit)
passed in 5885 s on 16 processes of one local machine.

The 28/59 check took 101 jobs and 22.8 runner-hours. The commands, hashes and run details are
in `data/al/PROVENANCE.md`. The paper's ratio `14/29` (`γ ≈ 6.14316`, Applegate and Lagarias'
Theorem 1.1) took 353 jobs and about 529 runner-hours with checker 1; `long_stopping_AL_14_29` is
proved. That assembly predates the paper-form corollary of 7.1. The re-check with checker 4 (run
46343478655: 16 chunk jobs, 4 bottom-assembly jobs and the assembly, 2 h 27 min and 26
runner-hours, all from one commit) proves `long_stopping_AL_14_29`, `_paper` and `_paper_num`.

The ratio `31/64` (`γ ≈ 6.21092`) is proved with checker 4 entirely on GitHub Actions: run
46359274933 (16 chunk jobs of 81–127 min, 28.3 runner-hours, the assembly, 2 h 40 min in all)
proves `long_stopping_AL_31_64` and `_paper`; the assembly-only run 46379224610 re-assembled `Final`
from the same shard oleans after `al_paper_31_64` was added, and also proves
`long_stopping_AL_31_64_paper_num` (`σ_T(n) > 6.21091 log n`, `σ(n) > 9.21932 log n`).

The ratio `20/41` (`γ ≈ 6.35976`) is proved the same way in one run, 46384851014 (20 chunk jobs of
102–158 min, 42.7 runner-hours, the assembly, 3 h 17 min in all): `long_stopping_AL_20_41`,
`_paper` and `_paper_num` (`σ_T(n) > 6.35975 log n`, `σ(n) > 9.46207 log n`).

The ratio `22/45` (`γ ≈ 6.40829`) is proved the same way in one run, 46489185494 (32 chunk jobs of
111–186 min, 76.3 runner-hours, at most 20 at a time; 6 h 53 min in all): `long_stopping_AL_22_45`,
`_paper` and `_paper_num` (`σ_T(n) > 6.40829 log n`, `σ(n) > 9.54123 log n`), with the claim
check against `Claims.paperNum_22_45`. Its compressed tree (127 MB) is above GitHub's file limit
and is committed in two parts with its sha256; every job joins and checks them.

The ratio `24/49` (`γ ≈ 6.44948`) is proved the same way in one run,
46589969677 (64 chunk jobs of 143–227 min, 202.9 runner-hours, at most 19 at a time; 15 h 53 min
in all): `long_stopping_AL_24_49`, `_paper` and `_paper_num` (`σ_T(n) > 6.44947 log n`,
`σ(n) > 9.60840 log n`), with the claim check against `Claims.paperNum_24_49`. Its compressed tree
(252 MB) is committed in four parts. A first run (46574679970) failed because `gen_al.py` ran out
of memory on the runner; commits `d18d4f7` and `78c3327` reduced its peak memory without changing
the generated modules.

The ratio `26/53` (`γ ≈ 6.48486`) is proved with checker 4:
`long_stopping_AL_26_53`, `_paper` and `_paper_num` (`σ_T(n) > 6.48486 log n`,
`σ(n) > 9.66611 log n`). Its tree (31 622 880 leaves, `1.29·10^12` kernel steps, v2 estimate)
was searched on a rented RTX 4090 in three runs that were joined after a host reboot and an
out-of-memory restart (`scripts/al_tree_recover.py` and the `SKIP` option of `al_gpu`); the
compressed tree (592 MB) is committed in nine parts. The 160 chunk shards were checked in runs
47272232527 (37 shards, then cancelled because it held all of the account's job slots) and
47359207703 (the rest, at most 14 jobs at a time; 414.9 runner-hours, 13 min–4 h 03 min per job).
The assembly run 47613383306 checked the 1020 `A` modules and `Final` with its axiom audit
(after the disk check and HTTP 503/502 download failures of the first attempts, see
`data/al/PROVENANCE.md`), but its job reached the 350-minute limit in the claim check: in the
classic form `Final` loads every `K` olean, which is slow in 16 GB. The claim check against
`Claims.paperNum_26_53` was then run on a local machine with the same commit and artifacts
(`Final` 2 min 35 s, claim check 26 s, 55.2 GiB peak memory) and passed.

The ratio `1/2` (`γ₀ = 2/log(4/3) ≈ 6.95212`, the constant of the random-walk model) is the
largest: it is Amano's bound `σ∞(n) ≥ 6.9521 ln n` (7.5), now checked by the kernel. It is proved
with checker 5 in module form (7.2, items 4–6): `long_stopping_AL_1_2`, `_paper` and `_paper_num`
(`σ_T(n) > (2/log(4/3)) log n` and `σ(n) > (3/log(4/3)) log n` for infinitely many `n`, with the
exact constants; `2/log(4/3) ≥ 6.95211` and `3/log(4/3) ≥ 10.42817` by `alGamma_1_2_ge`,
`alGammaC_1_2_ge`), with the claim check against `Claims.paperNum_1_2`. Its tree (`D = 76`,
`split = 16`, `Tbig = 14`, `W0 = 10^6`; 30 809 812 leaves down to level 27, `1.10·10^13` kernel
steps) was searched by `al_gpu` on the RTX 3080 of a local machine in 15.7 GPU-hours (23.5 h of
wall time), no failure; at 611 MB compressed it is the asset `tree-1-2.txt.xz` of the release
`al-tree-1-2`, and the workflow checks its sha256 (`data/al/tree-1-2.txt.xz.sha256`). The plan
has 134 512 chunk modules and 3 938 assembly modules in 256 shards. Run 48227102896 (commit
`f1c969d`, 2026-12-09/10) checked shards 0–127: 16 cost jobs (20.4 runner-hours) and 128 chunk
jobs of 119–232 min, 386.9 runner-hours, at most 14 at a time; one job (`chunks (19, 3)`) lost
its runner after 2.6 h and passed when re-run alone. Run 48613920585 (branch `al-1-2b`, commit
`f14e544`: the Lean sources of `f1c969d` and the newer `al.yml` and build scripts, with the same
checker key, so its shards combine with those of the first run) checked shards 128–255 (128 chunk
jobs of 121–237 min, 378.9 runner-hours, at most 24 at a time; one job (`chunks (204, 12)`) lost
its runner after 3.8 h and passed in 46 min when re-run alone, resuming from its cached parts),
the bottom assembly modules in 32 `assemble1` jobs of 17–32 min, and `Final` with its axiom
audit and the claim check (7 min): 21 h 33 min wall time for the run, 2 d 11 h 33 min from the
dispatch of the first run. The audit printed `AL assembly for T1_2 passed (axiom audit included)` and the claim check
`claim check for T1_2 passed: long_stopping_AL_1_2_paper_num proves Claims.paperNum_1_2 (axiom audit included)`. In module form `Final` and the claim check
open no `K` olean, so unlike `26/53` they fit the runner.

The ratio `15/31` (`γ ≈ 6.18963`, beyond the Applegate–Lagarias value) is proved with checker 3:
`long_stopping_AL_15_31`, `long_stopping_AL_15_31_paper` and `long_stopping_AL_15_31_paper_num`
(infinitely many `n` with `σ_T(n) > 6.18962 log n` and `σ(n) > 9.18460 log n`), each with a
passing `#guard_msgs` axiom audit (`[propext, Classical.choice, Quot.sound]`). The 16 chunk jobs
of run 46254585172 passed (66–140 min each). The assembly does not fit the memory of a GitHub
runner (7.2, step 4), so it was run on a local machine (Ryzen 9 9950X, 182 GB RAM) from the
generated modules and shard oleans of the GitHub runs, with the checker markers checked: 635 `A`
modules and `Final`, 8 in parallel, about 36 min wall clock. The kernel checked every chunk on
GitHub and every assembly module locally; since Lean does not re-check imported oleans, the result
relies on the downloaded `K` oleans being those of the GitHub chunk jobs and on the local build.
Hashes, timings and the trust statement are in `data/al/PROVENANCE.md`. The re-check with checker 4
(run 46424372631: 16 chunk jobs of 85–128 min, 29.2 runner-hours, the assembly, 2 h 59 min in all)
proves the same three theorems entirely on GitHub Actions, so the local assembly is no longer needed.

The hand-written claims (7.1) were checked for 14/29, 15/31, 31/64 and 20/41 by assembly-only runs at commit
`b59be9a` that reuse the chunk oleans of the checker 4 runs: 46458128976 (14/29), 46458147570
(15/31), 46458167008 (31/64) and 46458186390 (20/41), 1 h 03 min to 1 h 19 min each; each printed
"claim check for T<P>_<Q> passed"; the 22/45 and 24/49 runs above include the claim check, and for 26/53 it was run locally.

The `K` and `A` oleans of the 14/29 checker 4 run (46343478655) were also replayed locally with
`leanchecker` (lean4checker, shipped with the toolchain): all 10 526 `K` and 124 `A` modules and
`Final` passed (98 CPU-hours for the `K` modules), and so did the claim check
(`data/al/PROVENANCE.md`, "Replay of 14/29").

The same replay was done for the checker 4 runs of 15/31, 31/64, 20/41 and 22/45: all 69 015 `K`
modules (about 5 800 process-hours on two rented CPU machines), the 648 `A` modules, the four
`Final` modules and the four claim checks passed (`data/al/PROVENANCE.md`, "Replay of 15/31,
31/64, 20/41 and 22/45"). The 28/59 checker 4 test run (46339250673) was replayed the same way on the local machine (538 `K`
and 8 `A` modules, `Final` and the claim check, which that run predates), and so was a checker 4
run of 4/9 (47286902828). The 24/49 run 46589969677 was replayed on a rented 128-thread
machine: all 72 486 `K` and 436 `A` modules (about 1 940 process-hours), `Final` (18 s, 28.9 GB)
and the claim check passed. The 26/53 oleans were replayed too: all 181 281 `K` modules on rented
64-core servers (about 3 800 process-hours), the 1 020 `A` modules, `Final` (68 s, 57 GB) and the
claim check passed, and `alcheck` audited all 182 303 modules (`data/al/PROVENANCE.md`, "Replay and
axiom audit of 26/53"). The `1/2` oleans have not been replayed yet.

### 7.4 GPU search

The stage 1 of `al_vec` is repeated at every split depth: a class and each of its descendants are
searched again from their own frontiers. `scripts/al_gpu.cu` with `scripts/al_gpu_host.c` (which
includes `al_vec.c` verbatim; build with `scripts/al_gpu.mk`) takes the same arguments and
environment and prints the same lines. It searches the subtree of each task once, one CUDA block
per task, and derives from this single depth-first search the hints and the stage-1 work of every
class in the subtree; the host replays `al_vec`'s `tree()` decisions on these summaries. Stage 2
and the leaf output are `al_vec`'s own code, and tasks that fail or exceed the GPU resources are
rerun on the CPU (by `al_vec`'s `tree()` or by the CPU reference; `-DNOGPU` builds the same
algorithm without CUDA as `al_s1ref`). Soundness does not depend on this program, since every
leaf is checked again by the kernel.

Since commit `f3aa6fa`, `al_vec`, the GPU kernel and the CPU reference prune stage 1 the same way
(`PRUNE`, default on; `PRUNE=0` restores the old search exactly). A chain child made at a node
`y ≡ 2 (mod 9)` is `1 (mod 3)` in every lift, so it needs a doubling before its next odd move. It is
dropped, and the chain stops, when it can then neither close nor have a useful child. This is the
depth-1 case of Amano's look-ahead tables. The deeper tables (mod `3^(h+1)`) give nothing more
here, because in the class search an entry is known only mod 3. Only entries none of whose
descendants can close are removed, so every `S`/`L` line and the `# done` fields `tasks`,
`kernel`, `leaves`, `overW0` and `fail` are unchanged; `stage1=` drops by 15–23% (4/9, 28/59,
15/31 and 1/2 tests). The wall time changes little, because stage 2 and the CPU side dominate.
Trees committed before `f3aa6fa` carry the old `stage1=` values. The pruning concerns only the
search: the checker re-verifies every leaf.

The output (sorted lines and the `# done` line, apart from `time=`) was byte-identical to
`al_vec`'s on `4/9` and `28/59` (full and sampled) and on `14/29` samples. The full `28/59` tree took
about 105 s on an RTX 3080 with 4 CPU threads, against 7610 s for `al_vec` on 28 threads. Most of
the gain is algorithmic (one search per subtree instead of one per split depth); the GPU itself
contributes a factor of 1.1–11 over the CPU-only build of the same algorithm.

Limits of `al_gpu`. An entry is `{x mod 3^37, mask}`, where the mask has bit `k_v - 1` for the
exponent `k_v ≤ D` of each odd move; the deficit list and `k` are rebuilt from it, and the search
reads `x` only mod 9, so `x mod 3^37` suffices for `Lmax - split + 2 ≤ 37`. For `D ≤ 64` the mask
is one 64-bit word (16 bytes per arena entry); for `64 < D ≤ 120` it is two words (kernel
`kTasks<true>`, 24 bytes per entry, so `GPU_ARENA_BLOCK` costs 1.5 times the memory) and the host
keeps 128-bit masks. The bound 120 comes from `al_vec`'s own 128-bit entries (`x < 3·2^k`, shifted
by up to `2^6` within a chain), which the host uses for the root frontiers and the stage 2. Other
limits: `Lmax ≤ 41` (40 hints per class), `Lmax - split + 2 ≤ 48` levels per task, `mmax ≤ 40`.
Ratios between `16/33` and `24/49` need `D ≥ 65` (with `D ≤ 64` a sample of 2000 tasks keeps 10–16
classes with an empty frontier); on these samples the two-word build printed the same lines as
`al_vec`, and for `D ≤ 64` the same lines as the one-word build (see `data/al/PROVENANCE.md`). The
full `20/41` tree (`γ ≈ 6.35976`) needed more than its sample: `D = 65`, `Tbig = 270` leaves 45
failing leaves, `D = 67`, `Tbig = 300` none (4 308 246 leaves, `1.53·10^11` kernel steps, about
1 h on the RTX 3080; committed as `data/al/tree-20-41.txt.xz` and checked in run 46384851014, 7.3).

### 7.5 Amano's ratio-1/2 search on a GPU

`scripts/amano_gpu/` is a CUDA re-implementation of `make_cert.c` by Amano (2021 preprint; sources at `gitlab.com/KazAmano/collatz`), the search behind
`σ∞(n) ≥ 6.9521 ln n` for infinitely many `n` (ratio `1/2`). For every one of the 2 563 281 open
classes at level 15 (`l15.txt`), it searches the same pruned inverse trees and prints the same lines
as `make_cert.c`:
- the per-class `F` lines: the number of critical paths, the maximal level, and the counts per level;
- the final sum;
- in verbose mode, every certificate line.

Each item `(s0, l0)` of Amano's queue is a pure function of `(s0, l0)`. The GPU runs a stackless
depth-first search per item, with the `(2s-1)/3` child first and the smallest accepting depth kept.
This picks the same critical path as `make_cert`'s breadth-first search. Values are held as
`q·3^39 + r` in two 64-bit words, which cannot wrap for levels up to 37. Results are merged with
integer `atomicMin` and order-preserving compactions, so the output does not depend on batch sizes
or work splitting. Design, files and knobs: `scripts/amano_gpu/README.md`.

Validation: all comparisons were against the unmodified `make_cert.c`, and none differed.
- `F` lines and sum: about 9 000 roots in ranges and dense, random and heavy samples, under
  several batch and split settings.
- Verbose output: about 19 million certificate lines.
- Item mode: 7 484 items at levels 15–37, including the largest `s0` at every level.

Amano's pruning tables `ex6/10/14/16.txt` were produced by `gen_ex.c`, a C port of `make_ex.py`.
It reproduces the Python output byte for byte on all of X = 6, 8, 10 and 14 and on the first
5.3M lines of X = 16. Tables only speed up the search: on sampled roots, the verbose output was the
same with all tables and the mod-27 rule switched off.

Full run (2026-12-05): four rented RTX 3090 (Vast.ai) from about 07:50 to 20:06 JST, joined at 09:34 by
the RTX 3080 of a local machine; 626 blocks of 4096 classes. The rented GPU time was about 48
GPU-hours, of which about 10 were idle because of a bug in the block dispatcher; about 12.5 USD in
all.
- Every one of the 2 563 281 classes was certified.
- Total: 19 065 883 794 critical paths (levels 1–14 of the tree above level 15 included), equal
  to the 19 065 883 794 of Amano's paper.
- Maximal level: 37 (186 critical paths, the deepest below root 950004 of `l15.txt`).
- Counts per level: equal to Table 2 of the paper at every level 15–37
  (`scripts/amano_gpu/check_full.py`, `RESULT OK`).
- The 626 block outputs (`F` lines only, 38 MB compressed, with the check output and the run
  scripts) are the asset `amano-full-F.tar.xz` of the release `al-evidence-2026-12-01` (sha256
  `021a2bec14c6651eb7a1e8c0555142e44452cb27101c0f01eb32a08c2697805c`).

For comparison, `make_cert` on the same kind of machine needs about 610 times as long per root as one
GPU, about 0.6 CPU-years on a current desktop core. This matches the "about one CPU-year" of the paper.

This reproduces Amano's computation; it is not a Lean proof (the Lean proof of the same bound,
from our own tree, is in 7.3). An Amano certificate line is a witness
for `Covered 1 2 r (3^(l+1))`: its path from the terminal value reaches the class, with `k ≤ 2w` and
`w ≤ l < l + 1`. The obstacle is size. The certificate has about 1.9·10^10 leaves, about 6000 times
the 3.2M of the 15/31 tree. Even a compact path encoding is 40–75 GB, so it cannot go through the
`gen_al.py`/ALCover pipeline as it was then, in which `Final` imported every chunk.

Amano's tree is our AL tree at ratio `1/2`. An item `(s0, l0)` of `make_cert` is the class
`s0 mod 3^(l0+1)` of `al_vec`, and Amano's closing test is the AL `Covered` test at `P/Q = 1/2` with
no pruning. Run exactly (`al_vec` with `PRUNE = 0`, `D = T = 30`) from the classes 1 and 2 mod 3, the
AL closure closes 4, 0, 2, 4, 10, 28, 82, 242, 714, 2119, 6298, 18660, 54992, 159336, 453340 classes
at levels 2–16, which is Table 2 for `l = 1..15`, and leaves open exactly the 2 563 281 classes of
`l15.txt`. Below level 16 the certified class sets of 63 roots (up to 83 431 certificates each)
and the `F` lines of 1 509 roots (1 500 random and the 9 heaviest, up to 902 153 certificates)
are identical to `make_cert`.

Cost of our own pipeline at `1/2` (estimated by running `al_vec`'s adaptive search below sampled
level-16 classes and scaling to all 2 563 281; `D = 76`, `Tbig = 14`, no failure in the sample):
about `1.1·10^16` stage-1 steps (10 times `24/49`), `6.6·10^12` kernel steps and `1.9·10^8`
leaves (5 and 6 times `26/53`). The tree search would take about 4–5 GPU-days. The bottleneck is
the Lean side: with the present checker and plain imports, `Final` would read about 260 GB of
oleans. Lean's module system (assembly and `Final` import the chunk modules privately, so `Final`
opens none of them) and a cheaper checker (one certificate bit stream per leaf, about 0.43 times
the kernel time) were prepared for this; with them the estimate was about 1 000–1 250
runner-hours. They are now part of the pipeline, with a generation whose memory does not grow with
the tree; the `al_gpu` pilot with `W0 = 10^6` (Section 7.2, item 6) gives about 16–25 GPU-hours for
the tree and 750–820 runner-hours for the chunk jobs (estimates). The actual tree took 15.7
GPU-hours (30 809 812 leaves, `1.10·10^13` kernel steps, far fewer leaves than the `1.9·10^8` at
`W0 = 10^5`), and its check on GitHub Actions (7.3) proves `σ_T(n) > (2/log(4/3)) log n` for
infinitely many `n`.

## 8. The 2-adic map

`T` extends to `ℤ₂` by `T x = (x + par x (2x+1))/2`, and `Q x = ∑ par(T^i x) 2^i` reads the
parity sequence as a 2-adic integer.

- `2^k ∣ Q x - Q y ↔ 2^k ∣ x - y`, the range of `Q` is closed and dense, and `Q ∘ T = shift ∘ Q`:
  `Q` is an isometric bijection conjugating `T` to the shift (`Qequiv`, `Qequiv_conj`).
  Lagarias [1985, Thm L] states that `Q` is a measure-preserving homeomorphism (observed earlier by
  Terras and Pomerance); the isometry and an explicit inverse are in Bernstein–Lagarias [1996]. The finite levels (`parityVec`) are permutations of the residues mod `2^k`.
- Periodic points of the shift are `a/(1-2^p)`, so `ℤ₂` has exactly `2^p` points with
  `T^p x = x`, each rational with odd denominator (`card_periodic`, `periodic_rational`); rationality of
  the periodic points also follows from Bernstein's formula for `Q⁻¹` [1994].
- Haar measure on `ℤ₂` is constructed with `μ(closedBall a 2^-k) = 2^-k`; balls form a π-system
  generating the Borel σ-algebra. Isometric bijections and the shift preserve `μ`, hence so does
  `T`. The identity `μ(B ∩ shift^-k E) = 2^-k μ(E)` for balls `B` of radius `2^-k` gives
  ergodicity, exactness and, with approximation by cylinder sets, strong mixing. Measure
  preservation and strong mixing are due to Matthews–Watts [1984] (Lagarias [1985], Thm K).
- The parity sequence is a measure-preserving bijection onto the Bernoulli(1/2) product measure
  (so `T` is Bernoulli; cf. Lagarias [1985, Thm L], Bernstein–Lagarias [1996]). Mathlib's strong law and central limit theorem then give `s_n/n → 1/2` almost surely and
  `(s_n - n/2)/√n → N(0, 1/4)`; a block strong law over disjoint windows gives equidistribution of
  almost every orbit mod `2^k` for every `k` (Matthews–Watts [1984]; Lagarias [1985, Thm K]).
  The strong law and the CLT are immediate from the Bernoulli property; we know no specific source.
- **The 2-adic form of the conjecture.** Since `3 Q 1 = -1`, `ReachesOne n ↔ 3 Q(n) ∈ ℤ` for
  `n ≥ 1`, so the conjecture is equivalent to `3 Q(n) ∈ ℤ` for every positive integer
  (`conjecture_iff_three_mul_Q`). This is Lagarias' third form of the conjecture [1985, §2.8].
- **Bernstein's formula** (`Collatz/BernsteinFormula.lean`). If `y = 2^(d₀) + 2^(d₁) + ⋯` with
  `d₀ < d₁ < ⋯`, then `Q⁻¹ y = -∑ᵢ 2^(dᵢ) 3^(-(i+1))` [Bernstein 1994]. In terms of the bits of
  `y` (`1/3` is the 2-adic unit `Ring.inverse 3`):

  ```lean
  theorem TwoAdic.bernstein_formula (y : ℤ_[2]) :
      Qequiv.symm y = -∑' i, bv (bits y i) * 2 ^ i *
        Ring.inverse (3 : ℤ_[2]) ^ (1 + ((range i).filter (fun l => bits y l = true)).card)
  theorem TwoAdic.bernstein_formula_finite {r : ℕ} (d : Fin r → ℕ) (hd : StrictMono d) :
      (3 : ℤ_[2]) ^ r * Qequiv.symm (∑ i, (2 : ℤ_[2]) ^ d i) =
        -∑ i : Fin r, (3 : ℤ_[2]) ^ (r - 1 - i) * 2 ^ d i
  theorem TwoAdic.conjecture_iff_bernstein :
      Conjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (n : ℤ_[2]) = Qequiv.symm (m * Ring.inverse 3)
  ```

  The last is Bernstein's form `ℤ⁺ ⊆ Q⁻¹(⅓ℤ)`. The proof shows that the series `B b` of a bit
  sequence `b` has parity `b₀` and `T (B b) = B (shifted b)`, so `Q (B b)` and the 2-adic integer
  with bits `b` agree modulo every power of 2.
- **The autoconjugacy** (`Collatz/AutoconjugacyOmega.lean`, Monks–Yazinski [2004]). With
  `V y = -1 - y` (complement of the binary digits), `Ω = Q⁻¹ ∘ V ∘ Q` satisfies `T ∘ Ω = Ω ∘ T`
  (`T_Ω`), is an involution (`Ω_Ω`), an isometry (`Ω_isometry`), preserves Haar measure
  (`Ω_measurePreserving`) and flips parity (`par_Ω : par (Ω x) = 1 - par x`), so it has no fixed
  point (`Ω_ne_self`); `Ω 0 = -1` and `Ω 1 = 2`. Call `f : ℤ₂ → ℤ₂` solenoidal if
  `2^k ∣ x - y → 2^k ∣ f x - f y`. Then

  ```lean
  theorem TwoAdic.solenoidal_commute_iff (f : ℤ_[2] → ℤ_[2]) :
      (Solenoidal f ∧ ∀ x, T (f x) = f (T x)) ↔
        f = id ∨ f = Ω ∨ f = (fun _ => 0) ∨ f = (fun _ => -1)
  ```

  and the injective solenoidal maps commuting with `T` are exactly `id` and `Ω`
  (`solenoidal_injective_autoconjugacy`, `solenoidal_bijective_autoconjugacy`). The proof conjugates
  by `Q` and classifies the solenoidal maps commuting with the shift: each acts on every binary
  digit by the same map `Bool → Bool`.

## 9. Results from recent papers

### 9.1 Paradoxical sequences (Rozier–Terracol)

`Collatz/RozierTerracolParadox.lean` follows Rozier and Terracol [2025]. With `q = oddCount j n`, a
pair `(j, n)` is paradoxical if `j ≥ 1`, `n > 2`, `3^q < 2^j` and still `T^j n ≥ n`
(`RozierTerracol.Paradoxical`). The results, stated over `ℕ` after clearing denominators:

- Theorem 2.4: `3^q n + (3^q - 2^q) ≤ 2^j T^j n ≤ 3^q n + 2^(j-q) (3^q - 2^q)`
  (`lower_bound`, `upper_bound`).
- Lemma 2.5: `4 ∑_{r < 2^j} (2^j T^j r - 3^(q(r)) r) = j 4^j` (`sum_two_pow_mul_iterate_sub`).
- Lemma 3.1: for `N ≥ 1` and every `A` there are `a ≥ A` and `b` with `3^a < 2^b` and
  `(4N - 1) 2^b < 4N 3^a` (`exists_pow_window`), from the irrationality of `log 3 / log 2` and
  Dirichlet approximation.
- Theorem 3.2: if `n ≥ 2` and `T^j n ≥ n` for all `j`, there are paradoxical pairs `(j, 2^k n)` with
  arbitrarily large `oddCount` (`infinite_paradoxical_of_no_descent`), hence infinitely many
  (`paradoxical_infinite_of_no_descent`).
- Corollary 3.3:

  ```lean
  theorem RozierTerracol.conjecture_of_finite_paradoxical
      (h : {p : ℕ × ℕ | Paradoxical p.1 p.2}.Finite) : Conjecture
  ```

The paper's enumeration of the known paradoxical sequences is not included.

### 9.2 Syracuse valuation vectors (Tao)

`Collatz/TaoSyracuseValuation.lean` formalizes the elementary layer of Tao [2022]. Let
`syracuse n = oddPart (3n + 1)`, `syrVal n = ν₂(3n + 1)`, and let `syrVec k n` be the vector
`(syrVal (Syr^i n))_{i<k}`; for `a : Fin k → ℕ` put `vsum a = ∑ aᵢ` (written `|a|`) and
`off a = ∑_{i<k} 3^(k-1-i) 2^(a₀ + ⋯ + a_{i-1})`.

- (1.5)/(1.7): `2 ^ vsum (syrVec k n) * syracuse^[k] n = 3 ^ k * n + off (syrVec k n)` for every `n`
  (`TaoSyracuse.affine`).
- Lemma 2.1: if all `aᵢ ≥ 1`, `m` is odd and `2^|a| m = 3^k n + off a`, then `a = syrVec k n` and
  `m = Syr^k n` (`uniqueness`); vectors with entries `≥ 1` are determined by `|a|` and `off a`
  (`off_inj`).
- Lemma 6.2: `a ↦ off a / 2^|a|` is injective on vectors with entries `≥ 1` (`off_div_injOn`).
- An exact case of Proposition 1.9: for `M ≥ |a| + 1` exactly `2^(M - |a| - 1)` odd `n < 2^M` have
  `syrVec k n = a` (`card_syrVec_eq`); as a proportion of the odd `n < 2^M` this is `1/2^|a|`, the
  law of `k` independent `Geom(2)` variables (`prob_syrVec_eq`).
- `Syrac k : PMF (ZMod (3^k))`, Tao's `Syrac(ℤ/3^k)` (1.21), built from Mathlib's `PMF`, with the
  compatibility (1.22) (`Syrac_compat`) and the recursion
  `Syrac (k+1) = (3 Syrac k + 1) 2^(-Geom(2))` (`Syrac_succ`).

The main theorem of the paper (almost all orbits attain almost bounded values) is not formalized.

### 9.3 Conway's undecidability theorem (1972)

`Collatz/Conway/` proves that reaching 1 under a generalized Collatz map `g n = a_(n mod p) n + b_(n mod p)`
is undecidable: `Conway.exists_genCollatz_undecidable` gives one map with all `b_i = 0` for which
`{n | ∃ k, g^[k] n = 1}` is not `ComputablePred`, and `Conway.genCollatz_reach_one_undecidable` is the
uniform problem (map given as a list of integer triples). The route: Mathlib's halting problem for
`Nat.Partrec.Code` is the search for a step bound `y` with `evaln y c 0 ≠ none`; the primitive
recursive test is compiled along `Nat.Primrec'` into a structured counter program, then into a
counter machine with one unbounded search loop; the machine is encoded FRACTRAN-style (state and
registers as prime exponents, step `n ↦ a_(n mod P) n`, halting configuration sent to 1). FRACTRAN
halting is also undecidable in the Coq Library of Undecidability, and the unrefereed Lean repository
`moreisee/collatz-conjecture-lean` (November 2026, not checked by us) states a theorem of the same
shape; ours was written independently and is not the first in Lean.

## 10. Engineering notes

- **`decide +kernel` at scale.** The kernel evaluates `Nat` literals with GMP, so `Nat.rec` loops
  over hundreds of thousands of steps are feasible; memory grows with the work in one declaration.
  Combining thousands of chunk theorems by a linear chain of `have`s is super-linear (the types
  accumulate unevaluated sums); a balanced tree of explicitly typed theorems takes seconds.
- **Functions the kernel does not accelerate.** Evaluating `Nat.log2 (3^79335)` with
  `decide +kernel` did not finish; the bound was derived by `omega` from the convergent inequality.
- **Kernel numeral limits.** A single numeral is limited to `2^30` bits (128 MB), and `Nat.pow`
  is rejected when the predicted result is too large; exponents are therefore split as
  `(3^1048576)^q · 3^r`. Defeq checks between closed terms containing an unsplit huge power
  (core `instPowNat` against Mathlib's `Monoid.npow`) make the kernel attempt the full power, so
  certificates are stated with the power function abstracted.
- **Build tooling.** Modules compiled with `lean -o` have no Lake traces, so `lake build` would
  recompile them; the large verification and the generated Applegate–Lagarias modules are therefore
  outside the Lake graph and assembled by scripts. Lake's local artifact cache and remote `lake cache` exist but were not needed.

## 11. Limitations and outlook

- Nothing here proves the conjecture or excludes all cycles. The cycle results are bounded; the
  unbounded versions in the literature use Baker's theorem, which is not in Mathlib.
- The verified range (`2^40 ≈ 1.1·10^12`; `7.3·10^9` in CI) is far below published computations;
  each was chosen as the point where the cycle method with one pair of convergents saturates. The
  `2^40` verification was compiled once, on rented servers, and is not re-run by CI.
- Not formalized: Tao's theorem that almost all orbits attain almost bounded values (only the
  elementary layer of 9.2 is) and the full
  Steiner and Simons–de Weger theorems.
- `long_stopping_AL_28_59` and `long_stopping_AL_14_29(_paper, _paper_num)` are proved in generated modules that are checked on GitHub Actions; they
  are not part of `lake build` or `lake test`. The evidence is the workflow runs listed in 7.3.
  `long_stopping_AL_15_31` was first proved with checker 3 and a local assembly (too little memory
  on a runner), then re-checked with checker 4 entirely on GitHub Actions (run 46424372631).
- `31/64`, `20/41`, `22/45` and `24/49` are proved with checker 4 entirely on GitHub Actions (7.3);
  `26/53` too, except its claim check, which was run locally (7.3); its oleans were replayed with
  `leanchecker` and audited with `alcheck` like those of the other ratios.
- `1/2` (Amano's constant `2/log(4/3)`) is proved with checker 5 entirely on GitHub Actions (7.3);
  its oleans have not yet been replayed with `leanchecker` or audited with `alcheck`. Natural
  extensions are that replay, a larger modulus for the
  Krasikov–Lagarias exponent (`0.8812` at level 15 in the repository, `0.903` at level 18 on GitHub Actions; each level costs roughly 3 times the kernel time of the previous one), and an integrality argument for `m ≥ 2` in
  4.3.

## References

- D. Applegate, J. C. Lagarias, *Lower bounds for the total stopping time of 3x+1 iterates*,
  Math. Comp. 72 (2003), 1035–1049.
- D. J. Bernstein, *A non-iterative 2-adic statement of the 3N+1 conjecture*, Proc. AMS 121 (1994), 405–408.
- D. J. Bernstein, J. C. Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996), 1154–1169.
- J. H. Conway, *Unpredictable iterations*, Proc. 1972 Number Theory Conf., Univ. of Colorado,
  Boulder (1972), 49–52.
- R. E. Crandall, *On the "3x+1" problem*, Math. Comp. 32 (1978), 1281–1292.
- J. L. Davison, *Some comments on an iteration problem*, Proc. 6th Manitoba Conf. Numer. Math.
  (Winnipeg, 1976), Congr. Numer. 18 (1977), 55–59.
- S. Eliahou, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math.
  118 (1993), 45–56.
- C. J. Everett, *Iteration of the number-theoretic function f(2n) = n, f(2n+1) = 3n+2*,
  Adv. Math. 25 (1977), 42–45.
- C. Hercher, *There are no Collatz m-cycles with m ≤ 91*, arXiv:2201.00406 (2023).
- I. Korec, *A density estimate for the 3x+1 problem*, Math. Slovaca 44 (1994), 85–89.
- I. Krasikov, *How many numbers satisfy the 3x+1 conjecture?*, Internat. J. Math. Math. Sci. 12
  (1989), 791–796.
- I. Krasikov, J. C. Lagarias, *Bounds for the 3x+1 problem using difference inequalities*,
  Acta Arith. 109 (2003), 237–258.
- J. C. Lagarias, *The 3x+1 problem and its generalizations*, Amer. Math. Monthly 92 (1985), 3–23.
- K. R. Matthews, A. M. Watts, *A generalization of Hasse's generalization of the Syracuse
  algorithm*, Acta Arith. 43 (1984), 167–175.
- K. G. Monks, J. Yazinski, *The autoconjugacy of the 3x+1 function*, Discrete Math. 275 (2004),
  219–236.
- O. Rozier, C. Terracol, *Paradoxical behavior in Collatz sequences*, arXiv:2502.00948 (2025).
- J. Simons, B. de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*,
  Acta Arith. 117 (2005), 51–70.
- R. P. Steiner, *A theorem on the Syracuse problem*, Proc. 7th Manitoba Conf. Numer. Math. Comput. (Winnipeg, 1977),
  Congr. Numer. 20 (1978), 553–559.
- T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi 10
  (2022), e12.
- R. Terras, *A stopping time problem on the positive integers*, Acta Arith. 30 (1976), 241–252.
- G. J. Wirsching, *The Dynamical System Generated by the 3n+1 Function*, LNM 1681, Springer (1998).

## Appendix: size of the development

| Part | Size |
| --- | --- |
| Library `Collatz/` (45 files, plus 246 in `Collatz/LS12/`, `LS15/`, `LSF/`, `LSA/`, mostly generated) | 9197 lines (excluding those directories) |
| Tests `CollatzTest/` | 165 lines |
| Generated chunks `CollatzBig/` | 10 267 chunk modules (about 2 MB of source), assemblies of 24 077 and 17 124 lines; for `2^40` 1299 chunk modules (6.5 MB, 662 899 declarations) and an assembly of 2720 lines |
| Generated Applegate–Lagarias modules (from `data/al/`, not committed) | 28/59: 2903 chunk modules, 11 assembly modules; 14/29: 67 094 chunk modules, 230 assembly modules (checker 1), 10 526 and 124 (checker 4); 15/31: 11 105 and 134; 31/64: 11 383 and 134; 20/41: 16 545 and 150; 22/45: 29 982 and 230; 24/49: 72 486 and 436; 26/53: 181 281 and 1020 (checker 4); 1/2: 134 512 and 3 938 (checker 5) |
| Kernel certificates | numerals of up to 630 million bits (circuit), 270 million (m-cycles) |
| Computation | about 92 hours of compute for the clean rebuild on our machines; 1381 CPU-hours on rented servers for `2^40` (7311 modules); 17.1 runner-hours for the Krasikov–Lagarias level 18; 22.8 runner-hours on GitHub Actions for 28/59, about 529 for 14/29 (checker 1), 26 for its checker 4 re-check; checker 4 chunk jobs: 29.2 (15/31), 28.3 (31/64), 42.7 (20/41), 76.3 (22/45), 202.9 (24/49), 414.9 (26/53); checker 5 chunk jobs: 386.9 + 378.9 = 765.8 (1/2) |
