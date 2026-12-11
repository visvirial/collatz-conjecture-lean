# Provenance of the Applegate–Lagarias prefix trees

Each `tree-P-Q.txt.xz` is the output of the search in `TREE` mode of `scripts/al_vec.c` (or of
`scripts/al_gpu`, which prints the same lines) for the ratio `P/Q`. The format is:

- `# TREE ...`: the parameters of the run;
- `S r m`: the class `r mod 3^m` is split into its three children;
- `L r m ok work T_1,T_2,...`: a leaf, with the result of the C mirror of the kernel check
  (`ok = 1`), its estimated kernel steps and the per-level band hints;
- `# done ...`: totals (`stage1` = stage-1 search work, `kernel` = estimated kernel steps of all
  leaves, `leaves`, `overW0` = leaves above the work limit `W0`, `fail` = failed classes).

The trees are only hints for the kernel: `scripts/gen_al.py` turns a tree into Lean modules, and
each leaf becomes a `decide +kernel` theorem about `Collatz.LSA.chunk`, whose soundness
(`Collatz.LSA.chunk_sound`) holds for any hints. A wrong or missing entry makes the Lean check fail;
it cannot make it succeed wrongly. The same holds for the faster checker version 2,
`Collatz.LSA.V2.chunk` (`Collatz/LSA/V2.lean`, soundness `Collatz.LSA.V2.chunk_sound` in
`Collatz/LongStopAL2.lean`): it runs the same search in the same order, so the trees serve both. The programs that produced the trees are therefore not part of
the trusted base. `docs/overview.md`, Section 7, describes the method and the pipeline.

Build of the search programs:

```sh
gcc -O2 -fopenmp -o al_vec scripts/al_vec.c
# GPU version (CUDA, sm_86), in a directory holding al_vec.c, al_gpu.h, al_gpu_host.c, al_gpu.cu:
make -f al_gpu.mk -j4          # builds al_gpu and the CPU-only reference al_s1ref
```

The argument order is `P Q D split Lmax Tbig sample`; `TREE="W0 mmax"` selects the tree mode and
`OFFSET=o` starts at task `o` (with `sample = s`, the tasks `o, o + s, o + 2s, ...` are processed).

## Checker versions

`gen_al.py --checker 2` (the default of `gen_al.py`; `checker: "2"` in `al.yml`, whose default is
`5` since the preparation for 1/2) emits modules for version 2;
`--checker 1` emits the version 1 modules (`Collatz/LSA/Basic.lean`), byte-identical to the output
of `gen_al.py` before version 2 existed, so the runs below remain reproducible with it. On the same
modules the kernel checks version 2 2.6–3.0 times faster (measured with `lean -o` on sampled `14/29`
and `28/59` modules and on one `14/29` shard: 4715 s → 1657 s), with about 35% less peak memory.
All GitHub Actions runs listed below used version 1 (`--checker 1`); an assembly must use the
checker of the chunk runs whose oleans it downloads.

Version 3 (`--checker 3`, `checker: "3"` in `al.yml`; `Collatz/LSA/V3.lean`, soundness in
`Collatz/LongStopAL3.lean`) also needs a certificate per leaf, computed from the tree by
`scripts/al_cert.c`:

```sh
gcc -O2 -fopenmp -o al_cert scripts/al_cert.c
xz -dc tree-P-Q.txt.xz | ./al_cert P Q 2 cost > costs.txt   # v2steps, v3steps, scan per leaf
xz -dc tree-P-Q.txt.xz | ./al_cert P Q 2 > cert.txt         # with the masks and cover trees
```

`2` is the closer selection rule `H` (the value `al.yml` uses; all runs of one check must use the
same). The output depends only on the input lines, `P`, `Q` and `H`. `al_cert` checks that its
mirror of the version 2 search reproduces the `work` of every leaf (exit status 1 otherwise), and
like the hints, the certificates are not trusted: any certificate gives a sound check. For the
committed trees (`H = 2`):

| tree | v2 steps | v3 steps | scan | chunk modules (budget `2·10^6`) |
| --- | --- | --- | --- | --- |
| `4-9` | 4 636 128 | 418 072 | 366 676 | 1 |
| `28-59` | 4 275 524 136 | 311 201 020 | 247 475 960 | 538 |
| `14-29` | 99 614 855 878 | 6 423 811 558 | 4 608 987 205 | 10 526 |
| `15-31` | 104 514 276 878 | 6 770 744 939 | 4 848 495 457 | 11 105 |
| `31-64` | 107 560 039 093 | 6 938 626 414 | 4 978 823 543 | 11 383 |
| `20-41` | 153 339 248 085 | 9 923 948 518 | 7 306 405 527 | 16 545 |
| `22-45` | 251 295 255 804 | 17 768 572 949 | 13 278 145 290 | 29 982 |
| `24-49` | 526 054 897 987 | 42 915 226 713 | 32 102 327 549 | 72 486 |
| `26-53` | 1 286 611 689 899 | 108 374 289 152 | 79 810 534 297 | (printed by its generate job) |

(budget and module costs in units of `v3steps + 2·scan`; all leaves `work_mismatch = 0`.)

Version 4 (`--checker 4 [--group N]`, default `N = 8`, `checker: "4"` in `al.yml`;
`Collatz/LSA/V4.lean`, soundness in `Collatz/LongStopAL4.lean`) checks every leaf exactly as
version 3, with the same bands and the same `al_cert` certificate: a leaf `r mod 3^m` is checked by
`V3.chunkN P Q 64 (r % 3) js Ts n` through `V4.chunkR`, which computes `r % 3` and the `m - 1` further
base-3 digits `js` from `(r, m)`, checks `r < 3^m` and `r % 3 ≠ 0`, and unpacks the bands from 12-bit
digits. Only the statements differ. Each version 3 block is cut into maximal subtrees ("units") of
at most `N` leaves, and a unit `r mod 3^m` is proved as
`V4.Ok P Q r m := ∃ x, V4.blk P Q 64 64 r m x = true`, where `x` describes the unit's shape and its
leaves' bands and certificates (`V4.ok_intro x (by decide +kernel)`). `x` only steers the check:
`V4.ok_sound : Ok P Q r m → Covered P Q r (3^m)` holds for every `x`. The assembly modules
therefore hold neither lists nor certificates: a unit is `V4.ok_sound k_m_r`, and only every 4th
level of splits is a separate declaration. The packing into chunk modules, the costs, the shards and
the certificates are those of version 3; the shard marker is `v4` (hash of `lean-toolchain`,
`V2.lean`, `V3.lean` and `V4.lean`).

Why: Lean's import reads every imported olean completely, and `Final` imports all chunk and
assembly oleans. With version 3 these are about 17 GB for `15/31` (about 450 B per leaf is the
certificate; the rest is the elaborated `List ℕ` arguments and their copies in the assembly proof
terms), more than the 16 GB of a GitHub runner (see "Assembly of 15/31 (local)"). Measured on the
full `28/59` pipeline (local machine, budget `2·10^6`): chunk oleans 390 MB → 166 MB (132 636 leaves,
36 172 units), assembly oleans 374 MB → 18 MB, kernel time of the chunk modules +19% (`lean -o`
ratio per module 0.98–1.37; a declaration with more leaves is smaller but slower in the kernel, about
+12/+22/+33% for 4/8/16 leaves per unit). Estimate for `15/31`: about 3.5 GB of chunk oleans and
0.5 GB of assembly oleans, so `Final` needs about 10–11 GB.

From version 3 on, `al.yml` compiles the bottom assembly modules (all but `Final`) in `asm_shards`
`assemble1` jobs (2 `lean` processes each), and `Final` itself proves the few inner nodes above them
(`gen_al.py`), so only `Final` imports all oleans. The assembly job downloads the `assemble1` oleans
of the same run and checks that every bottom module is present.

Before any GitHub run, the `al.yml` jobs were simulated on a local machine (Ryzen 9 9950X, shared
with other work; every `run:` step executed verbatim, 4 cores and 4 `lean` processes per job):
`4/9` and `28/59` (4 shards) in full, including assemblies with the axiom audit, also from shard
oleans of two separate runs (identical generated modules and cache keys); `15/31` with 16 shards:
generate 675 s (artifact 91 MB, 11 105 chunk modules, 635 assembly modules), shards 0, 7 and 15
3901–4101 s each (of which 148–198 s for the certificates and modules of the shard), 569–570 MB of
oleans per shard. The full `15/31` check (chunks on GitHub Actions, assembly on a local machine)
is recorded under "Ratio 15/31" below.

Checker 5 (`Collatz/LSA/V5.lean`, soundness `V5.ok_sound` in `Collatz/LongStopAL5.lean`): one
certificate bit stream per leaf (`al_cert P Q H x7`, the same needed entries as checker 3) checked
in continuation-passing style, one leaf per chunk theorem `V5.Ok P Q r m`; `gen_al.py --checker 5`
packs leaves by the cost `1.33 ent + 0.92 nodes` (`al_cert ... x7cost`, in checker 4 units),
default budget `3.4·10^6` (`4·10^6` before the measurements on coarse leaves below; the local
validation in this paragraph used `4·10^6`). Local validation (Ryzen 9 9950X, shared, `nice 19`, 4 `lean` processes,
`scripts/al_build.sh`, 2026-12-05): `4/9` (1 chunk module, 2 assembly modules, `Final` with its
audit) and `28/59` (121 chunk modules, 20 assembly modules, `Final` with the audits of
`long_stopping_AL_28_59`, `_paper`, `_paper_num`, and the claim check against
`Claims.paperNum_28_59`) passed; the `28/59` chunk modules took 18 min wall on 4 processes, 272 MB
of `K` and 63 MB of `A` oleans. A stream with one flipped bit makes its chunk module fail (`4/9`
and `28/59`). On 49 sampled `28/59` chunk modules of checker 4 (`--group 8`), each compiled at
the same time as a checker 5 module of the same leaves: kernel time 0.43, `lean -o` time 0.46,
peak RSS 528 MB vs 785 MB, `K` olean size 1.7 times. Not yet run on GitHub Actions (`al.yml`
has the option `checker = 5` since the merge with the module form, and it is the default since
the preparation for `1/2` below).

Checker 5 on coarse leaves (2026-12-05, `kanon`, Ryzen 9 5950X shared with other work, Lean
4.36.0, module form, commit `70dbcc7`). Regions of 8 blocks of depth-first consecutive level-12
roots of `24/49` (658 roots) and `26/53` (552 roots), each in two cuts: the committed tree
(`W0 = 10^5`) and the same roots cut exactly at `W0 = 10^6` (inner nodes recomputed with
`al_cert`, hints the maxima of the children). Every chunk module was compiled with `lean -o`, the
checker 4 (`--group 8`) and checker 5 modules of the same leaves in one interleaved queue (12 at a
time), so both ran under the same load; all 756 modules passed. Kernel time (profiler "type
checking"):

| region, cut | leaves | checker 4 cost, kernel s | checker 5 cost, kernel s | c5/c4 kernel | c5 per unit / c4 per unit |
| --- | --- | --- | --- | --- | --- |
| 24/49, `W0 = 10^5` | 16 764 | 1.265·10^8, 7 700 | 5.67·10^7, 3 862 | 0.502 | 1.119 |
| 24/49, `W0 = 10^6` | 2 766 | 1.226·10^8, 7 322 | 5.38·10^7, 4 036 | 0.551 | 1.256 |
| 26/53, `W0 = 10^5` | 21 806 | 1.545·10^8, 9 281 | 6.77·10^7, 4 497 | 0.485 | 1.106 |
| 26/53, `W0 = 10^6` | 3 460 | 1.459·10^8, 8 593 | 6.30·10^7, 4 487 | 0.522 | 1.209 |

So `cost5` (fitted on `28/59`, where the ratio was 0.434) underestimates checker 5 by 11–12% on
the committed trees and by 21–26% at `W0 = 10^6`; the default budget became `3.4·10^6`. Going
from `W0 = 10^5` to `10^6` kept the kernel time within −7%…+5% with 16–17% of the leaves, and
shrank the oleans (all parts) to 0.67–0.71 times (checker 4) and 0.34–0.37 times (checker 5).
Peak RSS per `lean -o`: checker 5 0.50–0.54 GB (`10^5`) and 0.82–0.86 GB (`10^6`), checker 4
0.68–0.70 GB and 2.0–2.1 GB. Assembly (checker 5): an `A` module 9.3 s + 4.0 ms per class, 5.4–5.7
GB; `Final` 5.4 GB, 5.5–12 s. Generator memory of the whole-tree path grows with the leaves (about
400 B per leaf for checker 4, 750 B for checker 5); hence the streaming generation below.

## Files

| file | sha256 | commit |
| --- | --- | --- |
| `tree-4-9.txt.xz` | `192ecc253bba7d0f269e31c38d7cf723837ce95d68a170475599219145731baf` | `f33c17a` |
| `tree-28-59.txt.xz` | `af45f82d557912785638f96dff64731026e33566e89b985ebd7bbd1ae98267d3` | `45e2565` |
| `tree-14-29.txt.xz` | `84cf642ddeda754cf4a2d29c52a858114f158cc548d898e992d776a18c18ea78` | `b336bab` |
| `tree-15-31.txt.xz` | `0d769fd34f6b0d9d7f05063d69164b737ea26b3fc75dbadebc6a71ce7465a981` | `c62ac81` |
| `tree-31-64.txt.xz` | `2ccb69a00dc723640e7ad493f59b19a83d6fd3dd354ffa4149f79f2082292aef` | `fabdf0d` |
| `tree-20-41.txt.xz` | `8d1b2861c0979d6a00787cb7188a28b5603bddd498a8fd89959c7ebb2cbc7f6c` | `c16f6e4` |
| `tree-22-45.txt.xz` (2 parts) | `fe6aac1555bf203bf4bbc90367d883b1d7cf56f6c229d467f495caae873b342c` | `d693ec2` |
| `tree-24-49.txt.xz` (4 parts) | `72035c9015af88144c2fc86d9cf8461e4b959142d661241c44f5f7d38a5fcbd3` | `3533bc4` |
| `tree-26-53.txt.xz` (9 parts) | `c64fec164bb30be02efb7cb346c2954cb689a445ccba42a72f01e2c4dc5bb545` | `1976c98` |

## Ratio 4/9 (`γ = 1/(log 2 - (4/9) log 3) ≈ 4.881`)

Header lines (`xz -dc tree-4-9.txt.xz | grep '^#'`):

```
# TREE P=4 Q=9 D=60 split=6 Lmax=40 Tbig=200 W0=100000 mmax=34 sample=1 offset=0
# done tasks=82 stage1=11697060922 kernel=4636128 leaves=188 overW0=0 fail=0 time=467s
```

Command:

```sh
TREE="100000 34" ./al_vec 4 9 60 6 40 200 1 > tree-4-9.txt
```

A small instance, used to test the pipeline. `gen_al.py` (budget `2·10^6`, fan-in 1000): 188 leaves,
93 inner nodes, 4 636 316 estimated steps (kernel steps plus one per leaf), 3 chunk modules,
2 assembly modules.

First checker 3 runs (GitHub Actions, dispatched on 2026-11-29 from commit `ef31bec`, the merge
of checker 3; budget `2000000`, `AL_CERT_H = 2`; durations from `gh run view`):

- 46251022619, `4/9`, `shards = 1`: 1 chunk module; generate 10 s, chunks 36 s, assemble 319 s
  (6 min 11 s from dispatch to the end); "AL assembly for T4_9 passed (axiom audit included)".
- 46251033930, `28/59`, `shards = 4`: 538 chunk modules (134–135 per shard); generate 50 s,
  chunks 1020–1497 s (5376 s in all), assemble 935 s (41.5 min from dispatch to the end);
  "AL assembly for T28_59 passed (axiom audit included)".

Checker 4 run 47286902828 (2026-12-04, commit `ea8fa0e`, `shards = 1`, `asm_shards = 1`, budget
`2000000`): generate 1 min (`leaves=188 inner=93 work=1151424 chunk_modules=1 assembly_modules=2`,
`gen.tar.xz` sha256 `c1c7def146c4ebc65c10b3b0403cfcc53d3c18dea4b0de30d344327fd414ce50`), the chunk
job 2 min, the `assemble1` job 6 min, the assembly job 6 min (checker marker
`v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`), 15 min from dispatch to
the end: "AL assembly for T4_9 passed (axiom audit included)"; `Final` proves
`long_stopping_AL_4_9` and `long_stopping_AL_4_9_paper`. There is no hand-written claim for 4/9.

GitHub Actions (`.github/workflows/al.yml`, `shards = 3`, budget `2000000`), all successful:

- 46017604665: the whole check in one run (commit `f33c17a`);
- 46027927934 and 46028063910: the same check split over two runs, the second assembling with the
  shard oleans of the first (commit `9642c73`).

## Ratio 28/59 (`γ = 1/(log 2 - (28/59) log 3) ≈ 5.8217`)

Header lines:

```
# TREE P=28 Q=59 D=60 split=11 Lmax=40 Tbig=420 W0=100000 mmax=34 sample=1 offset=0
# done tasks=12038 stage1=2893805380458 kernel=4275524136 leaves=132636 overW0=0 fail=0 time=7610s
```

Command (CPU, 28 threads):

```sh
TREE="100000 34" ./al_vec 28 59 60 11 40 420 1 > tree-28-59.txt
```

`gen_al.py` (budget `2·10^6`, fan-in 1000): 132 636 leaves, 66 317 inner nodes, 4 275 656 772
estimated steps, 2903 chunk modules, 11 assembly modules, `Final` with
`Collatz.LSA.long_stopping_AL_28_59`.

Later, `scripts/al_gpu` reproduced this tree: its output (sorted lines and the `# done` line,
apart from `time=`) was byte-identical, in about 105 s on an RTX 3080 with 4 CPU threads.

GitHub Actions (`shards = 100`, budget `2000000`), all successful:

- 46032421992 and 46032440828: the chunk modules, 50 shards each (commit `45e2565`);
- 46043134239: the assembly with the shard oleans of both runs and the axiom audit (commit
  `5ad1e44`).

In total 101 jobs and 22.8 runner-hours.

Checker 4 test (commit `8759f6a`, one run 46339250673 with `shards = 4`, `asm_shards = 2`, budget
`2000000`): generate 1 min, the 4 chunk jobs 18–27 min, the 2 `assemble1` jobs 5 min, the assembly
job 5 min; `long_stopping_AL_28_59`, `long_stopping_AL_28_59_paper` and
`long_stopping_AL_28_59_paper_num` with the axiom audit passed, 39 min from dispatch to the end.
The claim check against `Claims.paperNum_28_59` did not exist yet (it came with `b59be9a`); it was
run on the replay below.

## Ratio 14/29 (`γ = 1/(log 2 - (14/29) log 3) ≈ 6.14316`, the value of Applegate and Lagarias)

Header lines:

```
# TREE P=14 Q=29 D=60 split=12 Lmax=40 Tbig=200 W0=100000 mmax=40 (merged from sample=10 offsets 0-9; offsets 4-7 by scripts/al_gpu)
# done offsets=10 stage1=18895040060246 kernel=99614855878 leaves=3016916 overW0=0 fail=0 
```

The tree was searched in ten parts (`sample = 10`, offsets `0 … 9`), each part a separate run:

```sh
# offsets 0-3 and 8-9: al_vec (CPU), on two machines of the local network
TREE="100000 40" OFFSET=$o ./al_vec 14 29 60 12 40 200 10 > tree-14-29-$o.txt
# offsets 4-7: al_gpu (GPU stage 1)
TREE="100000 40" OFFSET=$o ./al_gpu 14 29 60 12 40 200 10 > tree-14-29-$o.txt
```

The environment settings of `al_gpu` (`GPU_*`, `S2CAP`) were not recorded in the file; according
to `scripts/al_gpu.cu` they change resource use and speed, not the printed lines. Partial outputs
of `al_vec` for offsets 4–7 also exist; every line of them occurs in the corresponding `al_gpu`
output.

Merging. The file holds the `S` and `L` lines of the ten outputs, sorted in C-locale order (the
classes above level `split` are printed by offset 0 only). The `# TREE` line records the merge,
and the `# done` line holds the sums over the ten parts (`stage1`, `kernel`, `leaves`, `overW0`,
`fail`; it has no `tasks` or `time` field). Checks of the merged file:

- no class occurs twice, and every leaf has `ok = 1`;
- the leaf work sums to `kernel=99614855878`, and there are 3 016 916 leaves and 1 508 457 split
  classes; the deepest leaf is at level 23;
- `gen_al.py` accepts it, which requires that every class reached from `1, 2 mod 3` is either split
  or a leaf and that no class lies outside these subtrees;
- before the full run, `al_gpu` and `al_vec` gave byte-identical outputs on `14/29` samples.

`gen_al.py` (budget `2·10^6`, fan-in 1000): 3 016 916 leaves, 1 508 457 inner nodes,
99 617 872 794 estimated steps (about `9.96·10^10`), 67 094 chunk modules, 230 assembly modules,
`Final` with `Collatz.LSA.long_stopping_AL_14_29`.

GitHub Actions (`shards = 330`, commit `b336bab`):

- 46083436083 (run A): shards 0-164, all successful;
- 46083447454 (run B): shards 165-329; 16 queued jobs were cancelled by GitHub after waiting 24 h
  for a runner (not a check failure), the other shards succeeded;
- 46203061226: shards 294-329 again (cache hits for the ones already checked), all successful;
- 46217598205: assembly from the shard oleans of the three runs above (67 094 oleans), with the
  `#guard_msgs` axiom audit of `Final`: "AL assembly for T14_29 passed (axiom audit included)".

Every shard 0-329 has a successful job. The chunk jobs took about 529 runner-hours in total
(353 successful jobs), the assembly 3 h 20 min. `Collatz.LSA.long_stopping_AL_14_29` is proved.

The chunk runs above span two commits (`b336bab` for runs A and B, `82be6e6` for the rerun and the
assembly; `lean-toolchain`, `Collatz/LSA/`, `Collatz/LongStopAL.lean`, `gen_al.py`, `al_build.sh`
and `al.yml` are identical in both), predate the per-shard checker markers, and the rerun
46203061226 restored the shards already checked from `actions/cache` instead of recompiling them.

### Re-check of 14/29 with checker 4 (GitHub Actions, one run)

Run 46343478655 (commit `8759f6a15ec5d05f2fb62fe43ef8e748b3d529e9`, `p = 14`, `q = 29`,
`checker = 4`, `shards = 16`, `first = 0`, `count = 16`, `assemble = true`, `asm_shards = 4`, budget
`2000000`): chunks and assembly in one run from one commit, with no shard oleans of earlier runs.

- generate: 14 min; `leaves=3016916 v2=99614855878 v3=6423811558 scan=4608987205 fail=0
  work_mismatch=0` (the version 3 costs of the tree, from `al_cert 14 29 2 cost`),
  `leaves=3016916 inner=1508457 chunk_modules=10526 assembly_modules=124`,
  `gen.tar.xz` sha256 `bd3024f4dcb6442d270237e8861478e6091a92fba97ed64910b0d9d449734cbc`;
- 16 chunk jobs, 78–116 min each, 26.0 runner-hours in total;
- 4 `assemble1` jobs (the bottom `A` modules), 9–10 min each;
- assembly job 7 min (`Final` itself compiled in about 6 s), checker marker
  `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
  "AL assembly for T14_29 passed (axiom audit included)".

From dispatch to the end 2 h 27 min. This run proves `Collatz.LSA.long_stopping_AL_14_29`,
`long_stopping_AL_14_29_paper` and `long_stopping_AL_14_29_paper_num` (infinitely many `n` with
`σ_T(n) > 6.14316 log n`), each with the `#guard_msgs` axiom audit, from one commit on GitHub
Actions alone. It supersedes the checker 1 combination above as the evidence for `14/29` (that
record is kept as written).

### Planned V3 re-check of 14/29 (superseded by the checker 4 re-check above)

**Original plan, on hold pending checker 4 (kept as written).** The `15/31` assembly with checker 3 did not fit a GitHub runner
(peak memory about 25 GB against 16 GB of RAM; see "Assembly of 15/31 (local)" below), and the
`14/29` assembly below has the same format and almost the same size, so it would hit the same
memory limit. This plan will be re-planned with checker 4, a more compact chunk statement under
development. The text below is kept as written.

An end-to-end re-check with checker 3, all from one commit, to replace the combination above.
Generation (`al.yml` checker 3 commands, `AL_CERT_H = 2`, budget `2000000`, fan-in 1000; local run
on 8 threads): `al_cert 14 29 2 cost` exits 0 (`leaves=3016916 v2=99614855878 v3=6423811558
scan=4608987205 fail=0 work_mismatch=0`, 129 s), `gen_al.py --checker 3 --costs` writes
10 526 chunk modules and 596 assembly modules (plus `Final`), total cost `15 641 785 968`
(`v3steps + 2·scan`), 4 525 373 classes. LPT assignment of `al.yml` (`AL3_MODCOST = 30000`):

| shards | max shard load | modules per shard | est. GitHub "Check the chunk modules" time per shard (median / slowest) |
| --- | --- | --- | --- |
| 12 | 1.330·10^9 | ≤ 878 | 121 / 172 min |
| 16 | 0.997·10^9 | ≤ 658 | 91 / 129 min |
| 20 | 0.798·10^9 | ≤ 527 | 73 / 103 min |

(scaled by load from the measured `15/31` V3 chunk run 46254585172 at `b5e6f9b`, 16 shards of
equal planned load 1.050·10^9: "Check the chunk modules" took 3764–8165 s, median 5727 s
(95 min), maximum 8165 s (136 min), and whole jobs 3958–8428 s (66–140 min). That is 1.4 times the
local 65–68 min on chen at the median and about 2.1 times for the slowest runner, much more than
first guessed; the same runner spread, up to about 2x for equal loads, was seen in the `28/59` run
46251033930: 963–1439 s.) With 16 shards the slowest job should take about 135 min, well below the
350 min limit. We use `shards = 16`: 16 concurrent jobs.

Assembly estimate (rough): one 24 733-class `A` module took 102 s alone and 80–83 s as one of 4
parallel copies (the difference is load noise on chen), 8.5–8.7 GB peak RSS (6.8 GB of it the shared
Mathlib import), 47 MB of olean (1.9 kB per class). That is about 0.8–1.0 ms of wall time per class
with 4 processes, the same as the local `28/59` assembly (195 s for 198 953 classes), which took
637 s on GitHub (3.2 ms per class). Scaling linearly, the `Assemble and audit` step for 4 525 373
classes takes about 241 min, the whole job about 225–270 min. This extrapolation is uncertain in
both directions: `28/59` has only about 8 leaf-level `A` modules, so fixed costs weigh more there,
but runners differ by up to about 1.6x within one run, so a slow runner could take more than 300 min,
close to the 350 min limit. Disk: the early check needs `4525373·2.5 + 1048576 = 12 362 008` KiB
for the `A` oleans next to about 8.3 GB of `K` oleans; the `28/59` assembly runner had 112 GB free
on `/` after the cleanup (other runner images may differ; the early check stops the job if not).
If the assembly times out, only the assembly run has to be repeated (the shard artifacts are kept
for 30 days). A structural fix, not implemented: the 398 leaf-level `A` modules import only `K`
modules and `Collatz.LongStopAL3` and hold 4 525 175 of the classes, so they could be compiled in
a separate sharded stage, leaving only the 198 upper modules and `Final` to the last job.

(Outcome of the recalibration below: the `15/31` assembly run 46267551598 was cancelled by the
350 min job limit, and the measured binding limit is memory, not time; see "Assembly of 15/31
(local)".)

**Recalibrate the assembly before dispatch.** In the `15/31` V3 run above (4 807 022 classes,
1.06 times the classes of `14/29`) the assemble job was skipped; its assembly run, once made, is the
same configuration and gives a direct measurement. Before dispatching run 1 for `14/29` (both runs
must use the same commit, so a change to the workflow must come first), replace the estimate above
by that measured time (times 0.94); if the `15/31` assembly fits within 350 min with a clear margin,
so does `14/29`, otherwise implement the split above first.

Dispatch (both runs from the same commit, after no other `al.yml` run is active):

1. chunks: `p=14 q=29 checker=3 shards=16 first=0 count=16 assemble=false runs="" budget=2000000`;
2. assembly, dispatched after run 1 has finished: `p=14 q=29 checker=3 shards=16 first=0 count=0
   assemble=true runs="<id of run 1>" budget=2000000`.

Before run 1, `gh cache list` must show no `al-v3-T14_29-` entry, and in run 1 the step "Check
the chunk modules of this shard" must have run (not been skipped by a cache hit) in all 16 jobs;
then every `K` olean was compiled, and its `decide +kernel` proofs checked, in run 1.

What this closes compared with the proof above: all `K` oleans come from one chunk run at one
commit, with no cancelled or restored shards; the assembly refuses to run unless all 16 checker
markers equal its own checker (`v3` and the sha256 of `lean-toolchain`, `V2.lean`, `V3.lean`); the
assembly job uses no `actions/cache`, builds `Collatz` up to `LongStopAL3` from source, compiles
all 596 `A` modules and `Final` itself and runs the `#guard_msgs` axiom audit (in Lean v4.36
`#print axioms` does not walk the bodies of imported constants: it uses the per-declaration axiom
lists that each module stored in its olean when it was compiled, `exportedAxiomsExt` in
`Lean/Util/CollectAxioms.lean`, so the axioms of the `K` proofs reach the audit through the lists
written by the chunk jobs); and the checker is the independent V3 with certificates
(`V3.chunkN_sound'`) instead of v1. What stays trusted: the Lean toolchain and kernel, the Mathlib
oleans from `lake exe cache get`, that each chunk job really produced its `K` oleans with `lean -o`
(Lean does not re-check imported oleans; the `A` modules only check the types of the `K`
theorems, and the axiom audit relies on the axiom lists stored in the `K` oleans), and GitHub's runners and artifact storage. The markers are not attestations: the job
writes them itself, also on a cache hit, and they bind the checker version, not the commit (nor
does the cache key); this is why the cache precondition above is needed. "Check this shard's
oleans" only tests that the olean files are non-empty.

## Ratio 15/31 (`γ = 1/(log 2 - (15/31) log 3) ≈ 6.18963`, beyond the value of Applegate and Lagarias)

Header lines:

```
# TREE P=15 Q=31 D=62 split=12 Lmax=40 Tbig=200 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 stage1=30486116664271 kernel=104514276878 leaves=3204682 overW0=0 fail=0 time=850s
```

Command (RTX 3080, `scripts/al_gpu` of commit `5f363c7`, which keeps `x mod 3^37` and so allows
`D <= 64`; the earlier al_gpu needed `D <= 60`):

```sh
S2CAP=1 TREE="100000 40" ./al_gpu 15 31 62 12 40 200 1 > tree-15-31.txt
```

The search depth matters: with `D = 60` (the depth of Applegate and Lagarias, maximal weight 29)
the sample `sample = 2000, offset = 0` has 151 failed classes, all with an empty frontier at weight
29; `D = 61` leaves 8; `D = 62` (maximal weight 30) none. On that sample `al_vec` (D = 62) and the
new `al_gpu` print the same lines and `# done` line.

Checks of the file: no class occurs twice, no class is both split and a leaf, every leaf has
`ok = 1`, the leaf work sums to `kernel=104514276878`; 3 204 682 leaves, 1 602 340 split classes,
deepest leaf at level 25, hint lists of at most 29 nonzero entries, largest hint 200.

`gen_al.py` (budget `2·10^6`, fan-in 1000): 3 204 682 leaves, 1 602 340 inner nodes,
104 517 481 560 estimated steps, 70 337 chunk modules, 233 assembly modules. Four chunk modules
(`K00100`, `K20000`, `K50000`, `K69000`) were checked with `lake env lean` (37-84 s each).
These numbers are for checker 1/2; the check below used checker 3 (11 105 chunk modules, 635
assembly modules and `Final`, 4 807 022 classes).

`long_stopping_AL_15_31`, `long_stopping_AL_15_31_paper` and `long_stopping_AL_15_31_paper_num`
are proved: kernel-checked, and every `#print axioms` audit (`#guard_msgs`) in `Final` passed with
`[propext, Classical.choice, Quot.sound]`. The paper form: infinitely many `n` with
`σ_T(n) > 6.18962 log n` (`T`-steps) and `σ(n) > 9.18460 log n` (standard steps);
`γ(15/31) ≈ 6.18963`, beyond the value `6.14316` of Applegate and Lagarias (`14/29`).
The chunks were checked on GitHub Actions, the assembly on a local machine, because it does not
fit the memory of a GitHub runner.

### Chunks of 15/31 (GitHub Actions, checker 3)

Run 46254585172, dispatched at commit `b5e6f9b` (`p=15 q=31 checker=3 shards=16 first=0
count=16 assemble=false budget=2000000`): all 16 chunk jobs passed, 66-140 min each (see also the
timings quoted in "Planned V3 re-check of 14/29" above). The 16 artifacts `al-0` … `al-15` hold
the 11 105 `K` oleans.

The GitHub assembly run 46267551598 (dispatched at `6f5c992`, `count=0`, `assemble=true`,
`runs=46254585172`) generated the modules and started the assembly, but was cancelled by the
350 min job limit (the "Assemble and audit" step ran 13:50-19:33 UTC on 2026-11-29) while still
in the bottom level of the assembly modules, without output.

### Assembly of 15/31 (local)

Cause of the timeout, measured on `chen` (below). The assembly modules import the `K` oleans; for
`15/31` the `K` oleans are 8.85 GB and the `A` oleans 8.5 GB (about 1.9 kB per class), Mathlib
about 5.8 GB. Lean's import reads each imported olean fully and touches essentially every page
(the resident set is about the sum of the file sizes). Every upper assembly module and `Final`
import nearly all of it: peak RSS 24-25 GB (bottom-level modules up to 8.75 GB each, 6.3 GB for a
module with 1 class). With a 14 GB memory cap (cgroup, no swap) `Final` did not finish in 20 min,
after re-reading 1.2 TiB from disk. A GitHub runner has 16 GB of RAM and 4 vCPUs, so the assembly
cannot run there in this format. Only about 450 B per leaf of the `K` oleans is the certificate;
most of the rest is the elaborated `List ℕ` literals in the chunk theorem statements, which the
`A` proof terms duplicate. A more compact chunk statement (checker 4) is being developed so that
future assemblies fit a runner.

The assembly was therefore run on `chen` (AMD Ryzen 9 9950X, 182 GB RAM, Lean 4.36.0):

- source: a checkout of commit `ded3cf8` (`Collatz/LSA/` and `lean-toolchain` identical to
  `b5e6f9b`; `scripts/` and `Collatz/` identical to `6f5c992` except the `al_gpu` sources);
- generated modules: the `gen` artifact of run 46267551598 (`gen.tar.xz` sha256
  `d8da1ecaa9e93d5b9814d320f9a79a379a8f483e0281951c7c53bb70421aa8bd`, the same sha256 as printed
  by that run's generate job);
- chunk oleans: the 11 105 `K` oleans of the artifacts `al-0` … `al-15` of run 46254585172; all 16
  checker markers equal the checker of the checkout
  (`v3 6b8172a8ef17f848aae0383ec1567481b269f4e2f155d1af5ceb7c327fe1f109`);
- library: `lake build` of `Collatz.LongStopAL`, `Collatz.LongStopAL2`, `Collatz.LongStopAL3`
  and `Collatz.LongStopALCor`;
- assembly: the 635 `A` modules and `Final` compiled with `lean -o` exactly as
  `scripts/al_build.sh` does for `A`, 8 processes in parallel, in 13 dependency levels. Level 1
  (424 modules, 4 806 811 of the 4 807 022 classes) took 05:43-06:17 JST on 2026-11-30
  (33.7 min), the remaining 12 levels and `Final` 2 min; 16 503 s of `lean -o` time in total;
- result: `Final.olean` sha256 `7ef52a88a16f133190ed4d12e4f3cab1f47f15666c1aa5b5d226e60e464a59f3`;
  the log of `Final` is empty (all `#guard_msgs` audits passed).

What this establishes. The kernel checked every chunk module (in the GitHub chunk jobs) and every
assembly module and `Final` (on `chen`). Lean does not re-check imported oleans, so the result
relies on the `K` oleans being those produced by the GitHub chunk jobs (downloaded from the
artifacts, markers checked) and on the local build. Anyone with at least 32 GB of RAM can
reproduce the assembly from the artifacts (retained until 2026-12-29) or by re-running the
chunks.

### Check of 15/31 (GitHub Actions, checker 4)

Run 46424372631 (commit `b991a5e`, `p = 15`, `q = 31`, `checker = 4`, `shards = 16`, `first = 0`,
`count = 16`, `assemble = true`, `asm_shards = 4`), chunks and assembly in one run from one commit,
entirely on GitHub Actions. It replaces the local assembly above:

- generate: 15 min; `leaves=3204682 inner=1602340 work=16467735853 chunk_modules=11105
  assembly_modules=134`, `gen.tar.xz` sha256
  `9740a08a9de28c318c6692adad3c2b31b8c8c1644f67b0913e703ba6e8967481`;
- 16 chunk jobs, 85–128 min each, 29.2 runner-hours in total;
- 4 `assemble1` jobs, 8–11 min each;
- assembly job 6 min, checker marker
  `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
  "AL assembly for T15_31 passed (axiom audit included)".

From dispatch to the end 2 h 59 min.

## Ratio 31/64 (`γ = 1/(log 2 - (31/64) log 3) ≈ 6.21092`)

Header lines:

```
# TREE P=31 Q=64 D=64 split=12 Lmax=40 Tbig=420 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 stage1=52222227962068 kernel=107560039093 leaves=3268316 overW0=0 fail=0 time=1629s
```

Command (RTX 3080 with 6 CPU threads; `scripts/al_vec.c`, `al_gpu.h`, `al_gpu_host.c`, `al_gpu.cu`
and `al_gpu.mk` byte-identical to those of commit `b5e6f9b`; the lines are in output order, like
`tree-15-31`):

```sh
S2CAP=1 TREE="100000 40" OMP_NUM_THREADS=6 ./al_gpu 31 64 64 12 40 420 1 > tree-31-64.txt
```

Parameters. `D = 64` is the largest depth `al_gpu` allows. The band `Tbig` has to grow with `Q`:
`Tbig = 200` (about `6.5·Q` for `15/31`) fails for `31/64` at every `D` from 60 to 64 on the
sample `sample = 2000, offset = 0` (14-474 failed classes), while `Tbig = 420` (about `6.6·Q`) has no
failure there for `D = 63` and `D = 64`. Passing samples do not imply a passing tree: with
`D = 63, Tbig = 420` the samples `sample = 2000` (offsets 0, 1, 2) and `sample = 200` (offset 0)
had no failure, but the full search left 6 failed classes (`fail=6`, 3 265 642 leaves); only
`D = 64` gave `fail=0` on the full tree.

Checks of the file: no class occurs twice (in particular none is both split and a leaf), every leaf
has `ok = 1`, the leaf work sums to `kernel=107560039093`; 3 268 316 leaves, 1 634 157 split
classes, deepest leaf at level 26, hint lists of at most 30 nonzero entries, largest hint 420.
`al_cert 31 64 2 cost` (4 threads, 286 s) exits with status 0: `fail=0 work_mismatch=0`, its v2
steps sum to the `kernel` value, v3 steps 6 938 626 414, scan 4 978 823 543 (cost
`v3steps + 2·scan` = 16 896 273 500, 2.6% more than `15/31`).

`gen_al.py --checker 3 --costs` (budget `2·10^6`, fan-in 1000): 3 268 316 leaves, 1 634 157 inner
nodes, 11 383 chunk modules, 644 assembly modules and `Final` with
`Collatz.LSA.long_stopping_AL_31_64`. The generate step of `al.yml` (simulated locally, 4 threads)
took about 5.5-6 min (`al_cert ... cost` 282-286 s, `gen_al.py` 43 s, plus packing);
`gen.tar.xz` is 92.6 MB. With `shards = 16` (and `AL3_MODCOST = 30000`) every shard gets
711-712 modules and 1.0773-1.0775·10^9 cost units (15/31: about 1.03·10^9 per shard, 3901-4101 s
locally per shard), so a shard should take about 70 min in the local simulation, far
below the 350 min job limit. The certificates and modules of shard 0 (203 841 leaves, 711 modules,
231 MB of module text) took 108 s on 4 threads (`al_cert` again `work_mismatch=0`), and six of its
modules (cost 0.27-2.0·10^6) passed `lean -o` in 2.3-19.0 s each, one process at a time.
The assembly keeps about 1.9 kB per class (4 902 473 classes, about 9.3 GB of `A` oleans) next to
the `K` oleans, as for `15/31`. `long_stopping_AL_31_64` has not been checked (written before the check; see "Check of 31/64" below).

**Note (after the `15/31` check).** The `15/31` assembly needed about 25 GB of memory and did not
fit a GitHub runner (see "Assembly of 15/31 (local)"); a `31/64` assembly in the same format would
not fit either. The check of `31/64` will use checker 4; the estimates and the dispatch plan below
predate this finding.

The assembly time (about 3.5-4 h, extrapolated from the 3 h 20 min assembly of `14/29`, 4.5M
classes, checker 1) and its disk use (about 9.3 GB of `A` oleans plus about 16 x 570 MB of `K`
oleans) are estimates only: checker 3 assemblies have run only locally and only for the small
ratios `4/9` and `28/59`; none has run on a GitHub runner (the free-space handling of
docs/overview.md section 7 is untested) or at the size of `15/31`. Planned dispatch, in two runs
from the same commit, so that a failed assembly does not lose the chunk artifacts (kept 30 days):

1. chunks only: `p = 31`, `q = 64`, `shards = 16`, `first = 0`, `count = 16`, `assemble = false`,
   `runs` empty, `checker = 3`, `budget = 2000000`;
2. assembly only: the same `p`, `q`, `shards`, `checker`, `budget`, with `first = 0`, `count = 0`,
   `assemble = true` and `runs` = the id of run 1.

Preferably the checker 3 assembly on a runner is tried on `4/9` first.

### Check of 31/64 (GitHub Actions, checker 4)

Two runs, all on GitHub Actions; no local computation.

1. Run 46359274933 (commit `438856c`, `p = 31`, `q = 64`, `checker = 4`, `shards = 16`, `first = 0`,
   `count = 16`, `assemble = true`, `asm_shards = 4`, budget `2000000`): generate 15 min
   (`leaves=3268316 inner=1634157 work=16896273500 chunk_modules=11383 assembly_modules=134`,
   `gen.tar.xz` sha256 `4f8ab2b1ac1c55b62ec6201d36b03052b9e1816178932d2dad7e4dcb429a0ef1`); 16 chunk
   jobs of 81–127 min, 28.3 runner-hours in total; 4 `assemble1` jobs of 7–11 min; assembly job
   6.5 min, checker marker `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
   "AL assembly for T31_64 passed (axiom audit included)". 2 h 40 min from dispatch to the end.
   This proves `long_stopping_AL_31_64` and `long_stopping_AL_31_64_paper` (with `alGamma 31 64`).
2. Run 46379224610 (commit `e0686cb`, which adds `al_paper_31_64` to `Collatz/LongStopALCor.lean`
   and the numeric constants to `gen_al.py`; `count = 0`, `runs = 46359274933`, the other inputs as
   in run 1): the assembly only, from the shard oleans of run 1 (markers checked). The chunk
   modules are the same (`gen_al.py` changed only the text of `Final`); generate 15 min
   (`gen.tar.xz` sha256 `a3088276c754e4832deeee77a2ecd46954e8b545db91c2cc9e35c240df11c6e7`),
   4 `assemble1` jobs of 9–12 min, assembly job 9 min: "AL assembly for T31_64 passed (axiom audit
   included)". Its `Final.lean` contains `long_stopping_AL_31_64`, `_paper` and `_paper_num`, each
   with its `#guard_msgs` axiom audit.

`long_stopping_AL_31_64_paper_num`: infinitely many `n` with `σ_T(n) > 6.21091 log n` and
`σ(n) > 9.21932 log n` (`γ(31/64) = 6.2109157…`, `γ_C = 9.2193280…`).

## Ratio 20/41 (`γ = 1/(log 2 - (20/41) log 3) ≈ 6.35976`)

Header lines:

```
# TREE P=20 Q=41 D=67 split=12 Lmax=40 Tbig=300 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 stage1=185649669287623 kernel=153339248085 leaves=4308246 overW0=0 fail=0 time=3677s
```

Command (RTX 3080 with 6 CPU threads, `scripts/al_gpu` of commit `1fb9ae3`, the first with
two-word masks and so `D > 64`):

```sh
GPU_ARENA_BLOCK=300000 S2CAP=1 TREE="100000 40" OMP_NUM_THREADS=6 ./al_gpu 20 41 67 12 40 300 1 > tree-20-41.txt
```

Wall time 1 h 01 min (3134 s of GPU kernels), while the `D = 65` run below shared the GPU; no task
fell back to the CPU. `GPU_ARENA_BLOCK=300000` only halves the arena so that both runs fit the GPU
(the largest use was 393 911 entries; larger tasks are rerun with fewer blocks).

Parameters: the sample `sample = 2000, offset = 0` fails 11 classes at `D = 64` and none at
`D = 65`, `Tbig = 270`, but the full tree at `D = 65`, `Tbig = 270` had 45 failing leaves (run
stopped at 49 702 of 49 877 tasks). Rerun as roots by `al_vec`'s `tree()`, the first 10 of them
still fail at `D = 66`, `Tbig = 270` (the hints reach 267), 3 at `Tbig = 300` (`D = 65` or 66) and
1 at `Tbig = 350..500` (`D = 65` or 66); `D = 67`, `Tbig = 300` closes all 26 then known. The full
tree with `D = 67`, `Tbig = 300` has no failure.

Checks of the file: no class occurs twice, every leaf has `ok = 1`, the leaf work sums to
`kernel=153339248085`; 4 308 246 leaves, 2 154 122 split classes, deepest leaf at level 26, hint
lists of at most 32 nonzero entries, largest hint 299. The uncompressed file (652 444 966 bytes)
has sha256 `bdc5fc429e4c84002570ff03a4779c5a8140d9b64fad53bb9f99b9ee6515cee2` (compressed with
`xz -9 -T8`). The compressed file (80 705 480 bytes) is below GitHub's 100 MB limit but above its
50 MB warning size, as `tree-15-31.txt.xz` (62 MB) already is.

`al_cert 20 41 2 cost` (12 threads, 140 s, exit status 0): v2 steps 153 339 248 085, v3 steps
9 923 948 518, scan 7 306 405 527, `fail=0 work_mismatch=0`. `gen_al.py --checker 3 --costs`
(budget `2·10^6`, fan-in 1000): 4 308 246 leaves, 2 154 122 inner nodes, cost 24 536 759 572
units, 16 545 chunk modules, 851 assembly modules. The check has not been run:
`long_stopping_AL_20_41` was not proved at that point (written before the check; see below).

### Check of 20/41 (GitHub Actions, checker 4)

Run 46384851014 (commit `e0686cb`, `p = 20`, `q = 41`, `checker = 4`, `shards = 20`, `first = 0`,
`count = 20`, `assemble = true`, `asm_shards = 4`, budget `2000000`), chunks and assembly in one run
from one commit, entirely on GitHub Actions:

- generate: 19 min; `leaves=4308246 inner=2154122 work=24536759572 chunk_modules=16545
  assembly_modules=150`, `gen.tar.xz` sha256
  `f04eeee876de4b6399d94054bbd98fee011853e54d88f26908d47f226825b041`;
- 20 chunk jobs, 102–158 min each, 42.7 runner-hours in total;
- 4 `assemble1` jobs, 10–13 min each;
- assembly job 7 min, checker marker
  `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
  "AL assembly for T20_41 passed (axiom audit included)".

From dispatch to the end 3 h 17 min. Its `Final.lean` contains `long_stopping_AL_20_41`,
`long_stopping_AL_20_41_paper` and `long_stopping_AL_20_41_paper_num`, each with its `#guard_msgs`
axiom audit. `long_stopping_AL_20_41_paper_num`: infinitely many `n` with
`σ_T(n) > 6.35975 log n` and `σ(n) > 9.46207 log n` (`γ(20/41) = 6.3597555…`,
`γ_C = 9.4620753…`).

## Ratio 22/45 (`γ = 1/(log 2 - (22/45) log 3) ≈ 6.40829`)

Header lines:

```
# TREE P=22 Q=45 D=67 split=12 Lmax=40 Tbig=330 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 stage1=469107768014591 kernel=251295255804 leaves=6770962 overW0=0 fail=0 time=7493s
```

Command (a rented RTX 3090 on vast.ai, 128 CPU threads of which 24 used; `scripts/al_gpu` of
commit `b59be9a` built for `sm_86`, the build that reproduced the 15/31 tree, see
`data/al/ladder-samples.txt`):

```sh
S2CAP=1 TREE="100000 40" OMP_NUM_THREADS=24 ./al_gpu 22 45 67 12 40 330 1 > tree-22-45.txt
```

Wall time 2 h 05 min (7270 s of GPU kernels); no task fell back to the CPU
(`fallback tasks=0 (fail 0)`). Parameters: samples (`sample = 2000`, offsets 0, 1, 2) have no
failure at `D = 65`, `Tbig = 300` and at `D = 66`, `Tbig = 330` (`data/al/ladder-samples.txt`);
since the full 20/41 tree needed more than its samples (above), the full tree was run directly
with `D = 67`, `Tbig = 330`, and has no failure.

Checks of the file: no class occurs twice, every leaf has `ok = 1`, the leaf work sums to
`kernel=251295255804`; 6 770 962 leaves, 3 385 480 split classes, deepest leaf at level 26, hint
lists of at most 32 nonzero entries, largest hint 329. The uncompressed file (1 027 710 483
bytes) has sha256 `1f72322843c9ca2d85d8694bd720d13b25f66e8872f599bf552f624f244ea2cc`. The
compressed file (`xz -9 -T8`, 127 052 828 bytes, sha256
`fe6aac1555bf203bf4bbc90367d883b1d7cf56f6c229d467f495caae873b342c`) is above GitHub's 100 MB
file limit, so it is committed as `tree-22-45.txt.xz.part00` and `.part01` (`split -b 64M -d`)
with `tree-22-45.txt.xz.sha256`; every job of `al.yml` joins the parts and checks the sha256
(step "Join a split tree") before using the tree.

`al_cert 22 45 2 cost` (8 threads, 366 s, exit status 0): v2 steps 251 295 255 804, v3 steps
17 768 572 949, scan 13 278 145 290, `fail=0 work_mismatch=0` (1.79 times the v3 steps of 20/41).

### Check of 22/45 (GitHub Actions, checker 4)

Run 46489185494 (commit `d693ec2`, `p = 22`, `q = 45`, `checker = 4`, `shards = 32`, `first = 0`,
`count = 32`, `assemble = true`, `asm_shards = 6`, budget `2000000`), chunks and assembly in one run
from one commit, entirely on GitHub Actions:

- every job joined the two parts of the tree and printed `data/al/tree-22-45.txt.xz: OK` (40 jobs);
- generate: 29 min; `leaves=6770962 inner=3385480 work=44324863529 chunk_modules=29982
  assembly_modules=230`, `gen.tar.xz` sha256
  `65251ba61984cb84ecd87d53e68d89af0dafa67cc1cc927cae67cbc82150b7af`;
- 32 chunk jobs, 111–186 min each, 76.3 runner-hours in total; at most 20 ran at the same time
  (the last ones started 2 h 53 min after the first);
- 6 `assemble1` jobs, 11–13 min each;
- assembly job 14 min, checker marker
  `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
  "AL assembly for T22_45 passed (axiom audit included)" and "claim check for T22_45 passed:
  long_stopping_AL_22_45_paper_num proves Claims.paperNum_22_45 (axiom audit included)".

From dispatch to the end 6 h 53 min. `long_stopping_AL_22_45_paper_num`: infinitely many `n` with
`σ_T(n) > 6.40829 log n` and `σ(n) > 9.54123 log n` (`γ(22/45) = 6.4082912…`,
`γ_C = 9.5412336…`).

## Ratio 24/49 (`γ = 1/(log 2 - (24/49) log 3) ≈ 6.44948`)

Header lines:

```
# TREE P=24 Q=49 D=67 split=12 Lmax=40 Tbig=360 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 stage1=1137114370738436 kernel=526054897987 leaves=13490116 overW0=0 fail=0 time=39072s
```

Command (a second rented RTX 3090 on vast.ai, 96 CPU threads of which 24 used; the same
`scripts/al_gpu` build as for 22/45):

```sh
S2CAP=1 TREE="100000 40" OMP_NUM_THREADS=24 ./al_gpu 24 49 67 12 40 360 1 > tree-24-49.txt
```

Wall time 10 h 51 min (37 770 s of GPU kernels); no task fell back to the CPU
(`fallback tasks=0 (fail 0)`). Parameters: the sample `sample = 2000, offset = 0` has no failure
at `D = 65`, `Tbig = 320` (`data/al/ladder-samples.txt`); as for 22/45, the full tree was run
directly with `D = 67` and a larger band, `Tbig = 360`, and has no failure.

Checks of the file: no class occurs twice, every leaf has `ok = 1`, the leaf work sums to
`kernel=526054897987`; 13 490 116 leaves, 6 745 057 split classes, deepest leaf at level 26, hint
lists of at most 32 nonzero entries, largest hint 359. The uncompressed file (2 061 961 869
bytes) has sha256 `7351748a0c92c58c9654ff91b85ca3e10473362fa5f697786cc60cf1fb48adaa`. The
compressed file (`xz -9 -T16`, 251 939 888 bytes, sha256
`72035c9015af88144c2fc86d9cf8461e4b959142d661241c44f5f7d38a5fcbd3`) is committed in four parts
`tree-24-49.txt.xz.part00` … `.part03` (`split -b 64M -d`) with `tree-24-49.txt.xz.sha256`, joined
and checked by every job of `al.yml` as for 22/45.

`al_cert 24 49 2 cost` (7 threads, 16 min, exit status 0): v2 steps 526 054 897 987, v3 steps
42 915 226 713, scan 32 102 327 549, `fail=0 work_mismatch=0` (2.42 times the v3 steps of 22/45).

### Check of 24/49 (GitHub Actions, checker 4)

A first run, 46574679970 (commit `3533bc4`), failed in the generate job: `scripts/gen_al.py` ran
out of memory on the runner (16 GB) while holding the 13.5 million leaves. Commit `d18d4f7` cut
its peak memory (bands stored as `array('H')`, leaves kept out of the per-node work tables; peak
11.6 GB), and commit `78c3327` later halved it again (integer class codes, packed leaf records;
peak 5.4 GB); the generated modules are byte-identical before and after both changes (checked on
4/9 with checkers 1–4 and on 28/59 with checkers 2–4 and the `--group`, `--leaves`, `--only`
and `--partial` options).

Run 46589969677 (commit `d18d4f7`, `p = 24`, `q = 49`, `checker = 4`, `shards = 64`,
`first = 0`, `count = 64`, `assemble = true`, `asm_shards = 12`, budget `2000000`), chunks and
assembly in one run, entirely on GitHub Actions:

- every job joined the four parts of the tree and printed `data/al/tree-24-49.txt.xz: OK` (78
  jobs);
- generate: 63 min; `leaves=13490116 inner=6745057 work=107119881811 chunk_modules=72486
  assembly_modules=436`, `gen.tar.xz` sha256
  `05cfef6e31be53f575aa6982d1379d8d3c503b5dbd7d6dae43ab992984f619e1`;
- 64 chunk jobs, 143–227 min each, 202.9 runner-hours in total; at most 19 ran at the same time
  (the last one started 10 h 16 min after the first);
- 12 `assemble1` jobs, 10–15 min each;
- assembly job 51 min, checker marker
  `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`:
  "AL assembly for T24_49 passed (axiom audit included)" and "claim check for T24_49 passed:
  long_stopping_AL_24_49_paper_num proves Claims.paperNum_24_49 (axiom audit included)".

From dispatch to the end 15 h 53 min. `long_stopping_AL_24_49_paper_num`: infinitely many `n` with
`σ_T(n) > 6.44947 log n` and `σ(n) > 9.60840 log n` (`γ(24/49) = 6.4494756…`,
`γ_C = 9.6084024…`).

## Ratio 26/53 (`γ = 1/(log 2 - (26/53) log 3) ≈ 6.48486`)

Header lines of the committed tree:

```
# TREE P=26 Q=53 D=67 split=12 Lmax=40 Tbig=390 W0=100000 mmax=40 sample=1 offset=0
# done tasks=49877 fail=0 merged: run 1 (49002 tasks, cut by a host reboot, complete roots kept), run 2 (272 tasks, SKIP), run 3 (603 tasks, SKIP, GPU_BATCH=32)
```

Command (a rented RTX 4090 on vast.ai, EPYC 7742, 32 CPU threads used):

```sh
S2CAP=1 TREE="100000 40" OMP_NUM_THREADS=32 ./al_gpu 26 53 67 12 40 390 1 > tree-26-53.txt
```

The parameters were chosen as for 22/45 and 24/49 (`D = 67`), with a larger band, `Tbig = 390`.
The run was interrupted and resumed twice, and the file is the union of three runs:

1. Run 1 (the `scripts/al_gpu` build of 22/45 and 24/49): after 575 batches (29 h 6 min,
   49 002 of 49 877 tasks done) the host rebooted. `scripts/al_tree_recover.py` (commit
   `685537d`) computed, for every root class of level `split = 12` that occurs in the file, the
   number of classes of level `mmax` its leaves cover; all 55 300 roots were complete (none
   partial, none over-covered), so the whole file (4 426 337 442 bytes) was kept, and the list of
   its roots was written out.
2. Run 2: the same command with `SKIP=<that list>` (the option added to `scripts/al_gpu_host.c`
   in `685537d`: the tasks of the listed roots are not run and the levels above `split` are not
   printed again); `al_gpu` reported "49002 of 49877 tasks skipped, 875 to run". Its first batch
   (272 tasks, 6 926 s) was written out; the second batch, of the same size, was killed (exit
   status 137, most likely out of memory: after a restart the batch size is sized again from
   the first batch, while the original run had come down to 32 tasks per batch).
3. Run 3: the records of runs 1 and 2 recovered again (55 572 complete roots, none partial),
   then the same command with the new list and `GPU_BATCH=32`: "49274 of 49877 tasks skipped,
   603 to run", 19 batches, 14 645 s, exit status 0, `fallback tasks=0 (fail 0)`.

`scripts/al_tree_recover.py` was tested on 4/9 first: a full run cut at 60 % and resumed with
`SKIP` gives the same records as the uninterrupted run. The committed file is run 1 + the records
of runs 2 and 3 + the `# done` line above.

Checks of the merged file: `scripts/al_tree_recover.py` finds 56 175 roots, all complete, none
partial or over-covered; no class occurs twice; every leaf has `ok = 1`; 31 622 880 leaves and
15 811 439 split classes (two ternary trees: `L = 2S + 2`), the leaf work sums to
1 286 611 689 899 (2.45 times 24/49); deepest leaf at level 26, hint lists of at most 32 nonzero
entries, largest hint 389. The uncompressed file (4 926 884 210 bytes) has sha256
`110700fbe119792f1d9a9b536bf1cb26ad0c3037fa9e10239727258f7c64c80a`. The compressed file
(`xz -9 -T32`, 592 060 604 bytes, sha256
`c64fec164bb30be02efb7cb346c2954cb689a445ccba42a72f01e2c4dc5bb545`) is committed in nine parts
`tree-26-53.txt.xz.part00` … `.part08` (`split -b 64M -d`) with `tree-26-53.txt.xz.sha256`.

`al_cert 26 53 2 cost` (64 threads, 28 min, exit status 0): v2 steps 1 286 611 689 899, v3 steps
108 374 289 152, scan 79 810 534 297, `fail=0 work_mismatch=0` (2.53 times the v3 steps of 24/49).

The `err` logs of the three runs and the root lists are kept with the other local evidence.

### Check of 26/53 (GitHub Actions, checker 4; the claim check local)

Three runs on GitHub Actions; the chunk modules, the bottom assembly modules and `Final` with its
axiom audit were checked there, and the claim check, which ran out of time on the runner, was
completed on a local machine with the same commit and artifacts.

- Run 47272232527 (commit `053e7ae`, `shards = 160`, no `max-parallel`): cancelled after 37
  chunk shards had passed, because it held all 20 job slots of the account (shared with other
  projects). `max-parallel: 14` was added in `f84afbb`.
- Run 47359207703 (commit `f84afbb`, `p = 26`, `q = 53`, `checker = 4`, `shards = 160`,
  `first = 0`, `count = 160`, `assemble = true`, `asm_shards = 24`, budget `2000000`,
  `runs = 47272232527`):
  - generate: 3 h 06 min; `leaves=31622880 inner=15811439 work=267995357746
    chunk_modules=181281 assembly_modules=1020`, `gen.tar.xz` sha256
    `cbeab127f3538367e567a3b9031fe52e53524d5bb17cbc80cbd90dfe16204d87`;
  - 160 chunk jobs, 13 min–4 h 03 min each, 414.9 runner-hours in total; at most 14 ran at the
    same time (the last one started 31 h 26 min after the first); 32 of them restored the oleans
    of a shard of the cancelled run from the Actions cache (the other 5 had been evicted);
  - the `assemble1` jobs stopped at the disk check of `scripts/al_asm_check.sh`, which reserved
    the checker 3 size of 2.5 kB per class: "47434319 classes: need about 119634373 KiB …
    67599820 KiB available". Commit `49875d7` reserves 1 kB per class for checker 4.
- Run 47613383306 (commit `49875d7`, `count = 0`, `assemble = true`, `asm_shards = 24`,
  `runs = 47272232527 47359207703`; its `gen` has the same 1022 files as that of 47359207703,
  `gen.tar.xz` sha256 `e59d8aa8be1b6ca02e933b88ed9460c130c00fda989401280d1fce907c32d38f`, the
  tarballs differing only in timestamps):
  - attempt 1: the `assemble1` downloads failed with HTTP 503 "Egress is over the account limit"
    (each of the 24 jobs downloaded all 28 GB of `al-*`; see "Assembly downloads" below);
    attempt 2: HTTP 502 on one download;
  - attempt 3: the 24 `assemble1` jobs passed (21–63 min each, 14.6 runner-hours); the assembly
    job, with checker marker
    `v4 48848ad82e3f0468d11c789d3a31821a0042514ac55ae75c9b2bf55fce97db5c`, built `Final` in
    3 h 20 min and printed "AL assembly for T26_53 passed (axiom audit included)"
    (2026-12-06 14:17 UTC); the claim check that follows was still running when the job reached
    its 350-minute limit and was cancelled (16:08 UTC). For 24/49 `Final` took 21 min; the
    slowdown here (2.3 times the classes, about 10 times the time) is attributed to memory: in
    the classic form `Final` loads every `K` olean, and a runner has 16 GB.
- Local completion (2026-12-07): with the same commit `49875d7` and the same artifacts (`al-*` of
  both chunk runs, `asm-*` and `gen` of 47613383306; 182 461 files, every shard's checker marker
  equal to the one above), `scripts/al_build.sh` (`A` mode: `Final`, its axiom audit and the claim
  check) printed "AL assembly for T26_53 passed (axiom audit included)" and "claim check for
  T26_53 passed: long_stopping_AL_26_53_paper_num proves Claims.paperNum_26_53 (axiom audit
  included)" (`Final` 2 min 35 s, claim check 26 s, peak resident memory 55.2 GiB).

`long_stopping_AL_26_53_paper_num`: infinitely many `n` with `σ_T(n) > 6.48486 log n` and
`σ(n) > 9.66611 log n` (`γ(26/53) = 6.4848612…`, `γ_C = 9.6661139…`).

The selective downloads and the module form, added after these runs (below and in
"Preparation for ratio 1/2"), cut the assembly downloads of 26/53 from 716 GB to 72 GB and let
`Final` read no `K` olean.

## Claim checks against the hand-written statements

`Collatz/LSA/Claims.lean` states each result by hand (`Claims.paperNum_P_Q`, importing only
`Collatz.Basic`). From commit `b59be9a` on, `scripts/al_build.sh` compiles after `Final` a file
`ClaimCheck_T<P>_<Q>.lean` with `theorem claim_check : Collatz.LSA.Claims.paperNum_P_Q :=
Collatz.LSA.long_stopping_AL_P_Q_paper_num` and a `#guard_msgs` audit that its axioms are exactly
`[propext, Classical.choice, Quot.sound]`.

Four assembly-only runs at `b59be9a` (`count = 0`, `asm_shards = 4`; the `K` oleans are the
artifacts of the earlier checker 4 run given in `runs`; generate, the 4 `assemble1` jobs and
the assembly job run again from this commit):

| ratio | run | `runs` | `gen.tar.xz` sha256 | time |
|---|---|---|---|---|
| 14/29 | 46458128976 | 46343478655 | `86863f9a5c49d80702200fe756029a8c45052a062294fbb327dbfa24baf3335c` | 1 h 03 min |
| 15/31 | 46458147570 | 46424372631 | `7e7d881b0fc87c822e6fc76bf640af710151472f544dcd90ddbeddc4d7677773` | 1 h 11 min |
| 31/64 | 46458167008 | 46359274933 | `79d11997875449cd6c17fcaa97ec2b7c1db529b449e8d0fdabdb13550d91fb17` | 1 h 11 min |
| 20/41 | 46458186390 | 46384851014 | `7856ccb53c69082807477fed29cc3ddea6a81125a396bd82b5f753e12e43cde2` | 1 h 19 min |

The generate jobs print the same `leaves`, `work`, `chunk_modules` and `assembly_modules` as the
original runs; the tarball hashes differ from the originals, but for 14/29 the extracted files
(127) are identical to those of run 46343478655 (`diff -r`). All four printed
"AL assembly for T<P>_<Q> passed (axiom audit included)" and
"claim check for T<P>_<Q> passed: long_stopping_AL_<P>_<Q>_paper_num proves
Claims.paperNum_<P>_<Q> (axiom audit included)".

## Replay of 14/29 (checker 4) with `leanchecker`

The v4.36.0 toolchain ships `leanchecker` (lean4checker): `leanchecker M` loads the imports of `M`
from their oleans and sends every declaration of `M` to the kernel again. On 2026-11-30/12-01 the
oleans of run 46343478655 were downloaded (`gh run download`: `al-0` … `al-15`, 10 526 `K` oleans,
and `asm-0` … `asm-3`, 124 `A` oleans) and replayed, one `leanchecker` process per module, with
the toolchain `leanprover/lean4:v4.36.0`:

- `K00000` … `K03699` on `kanon` (14 processes), `K03700` … `K10525` on a local machine (8
  processes); all 10 526 exited with status 0 and printed nothing; up to 94 s per module, 98
  CPU-hours in total, about 0.55 GB per process. The `K` modules import only the checker modules
  `Collatz.LSA.*` (no Mathlib);
- the 124 `A` modules on the local machine (2 processes, `LEAN_PATH` of `lake env` at commit
  `3c1111c` plus the downloaded oleans): all exited with status 0 and printed nothing; up to 27 s,
  1208 s in total;
- `Final` compiled from the run's `gen.tar.xz` (sha256 `bd3024f4…`) with `lean -o` (4 s, empty
  log, so its `#guard_msgs` audits passed; `Final.olean` sha256
  `5c5459344d545ba8fa07b48a7ff5f091e0a97463b8d3b1597152820be28b4dc9`), then replayed with
  `leanchecker` (10 s, status 0);
- the claim check file of `scripts/al_build.sh` for `T14_29` (`claim_check :
  Claims.paperNum_14_29` with its axiom audit) compiled with an empty log.

What this adds. The chunk and assembly theorems of the 14/29 checker 4 run were checked by the
kernel a second time, on our own machines, from the oleans GitHub produced. Not replayed: the
library and Mathlib oleans (the library built locally by `lake build`, Mathlib from
`lake exe cache get`). What this does not add: `leanchecker` replays the declarations against
whatever axioms they use, so a `K` proof that used `sorryAx` would replay with status 0, and the
axiom audit of `Final` (also in the local compile above) reads the per-declaration axiom lists
stored in the downloaded `K` and `A` oleans (see the 14/29 section above) instead of the replayed
proofs. The absence of axioms other than the three in the `K` proofs therefore still rests on the
oleans' stored axiom lists, as written by the chunk jobs. This applies to every `leanchecker` replay
below; the retroactive `alcheck` audit (below) collects the axioms from the proof terms instead.

## Replay of 15/31, 31/64, 20/41 and 22/45 (checker 4) with `leanchecker`

The same replay as for 14/29, for the four checker 4 ratios between 15/31 and 22/45, on
2026-12-01 … 12-03 (toolchain `leanprover/lean4:v4.36.0`, library at commit `78c3327`, Mathlib
`fc4f59e5`). The `K` oleans come from the original runs, the `A` oleans and `Final.lean` from
the claim-check runs (the two runs generate the same modules; every `A` module loaded its `K`
imports from the other run's oleans without error):

| Ratio | `K` oleans (run) | `A` oleans, `Final.lean` (run) | `K` | `A` | longest `K` | `Final.olean` sha256 |
|---|---|---|---|---|---|---|
| 15/31 | 46424372631 | 46458147570 | 11 105 | 134 | 304 s | `950192ec05fa9c7c5fe8408827b32cf1703db5ed0f1aef6b3d37552154e16bee` |
| 31/64 | 46359274933 | 46458167008 | 11 383 | 134 | 309 s | `a014bedf38b62c06611fa8588ef4e614eeb111be957a8cfa367664089dafc4af` |
| 20/41 | 46384851014 | 46458186390 | 16 545 | 150 | 404 s | `8e8636cd391cabe9b6bb655a0611aa39a8b7ae2fc9eab81971f059b26558209e` |
| 22/45 | 46489185494 | 46489185494 | 29 982 | 230 | 759 s | `eef3e15cd055afb1bbad9d127e0ce45dda4621e59f67bda82e556b0dc53e39da` |

- `K` modules: one `leanchecker` process per module on two rented CPU machines (Vast.ai, an EPYC
  9654 and then an EPYC 7V12, up to 128 processes); about 5 800 process-hours in total. Every
  `K` module of the four ratios (69 015, the `chunk_modules` of the runs) has a run with status 0.
  Nonzero statuses in the result files are 143 (processes stopped when the work moved between
  machines) and 1 (1 218 attempts on 15/31 modules while 7 of the 15/31 artifact downloads were
  truncated); each of those modules was replayed again from complete oleans and passed.
- `A` modules: the 418 of 15/31, 31/64 and 20/41 on the EPYC 7V12, the 230 of 22/45 on a local
  machine; all exited with status 0.
- `Final`: compiled from the run's `Final.lean` with `lean -o` (empty logs, so the `#guard_msgs`
  audits passed), replayed with `leanchecker` (status 0), and the claim check file of
  `scripts/al_build.sh` (`claim_check : Claims.paperNum_<P>_<Q>` with its axiom audit) compiled
  with an empty log, for each of the four ratios. 22/45 ran on the local machine; the other three
  on `chen`, because importing `Final` maps more than 11 000 oleans at once and the rented
  container's `vm.max_map_count` (65 530) was too small (`failed to read file …K09908.olean`).

What this adds is the same as for 14/29: every chunk, assembly and final theorem of these four
checker 4 runs was checked by the kernel a second time, outside GitHub, from the oleans GitHub
produced. The result files, logs and scripts are in `leanchecker-replay-2.tar.xz` (sha256
`1d8d83aa9d74aeec4d1ab8ebf1fa065430c9412d78e5c81a7e03ba85619bfc5a`) of the release below.

## Replay of 4/9 and 28/59 (checker 4) with `leanchecker`

On 2026-12-04 the oleans of the checker 4 test run 46339250673 (commit `8759f6a`; artifacts `al-0`
… `al-3`, 538 `K` oleans, `asm-0` and `asm-1`, 8 `A` oleans, and `Final.lean` from `gen`) were
replayed on the local machine with the toolchain `leanprover/lean4:v4.36.0` and a local build of
the library, one `leanchecker` process per module: all 538 `K` modules (exit status 0; 5.7
process-hours, longest 51 s) and all 8 `A` modules passed; `Final` compiled with `lean -o`
(Final.olean sha256 `ca8d2452f8edddf4a66addd546e14f3309e8a304cf6d1beff3f3c65fff358d31`), was
replayed with `leanchecker` (status 0), and the claim check file (`claim_check :
Claims.paperNum_28_59 := long_stopping_AL_28_59_paper_num` with its axiom audit) compiled with an
empty log. The result files and the script are in `leanchecker-replay-28-59.tar.xz` (sha256
`8bf6d6d45d992022233e988cb9f13ee5e5433e519817bd7441bc41bbe649347c`) of the release below.

The same on 2026-12-04 for the 4/9 run 47286902828 (its 1 `K` olean, 2 `A` oleans and
`Final.lean`): all three modules passed, `Final` compiled (Final.olean sha256
`dfd769971da8bdd0e29d3c8fe90615d17bc0b1ba4d9a802a0628d3d89bde7881`) and was replayed with status 0
(no claim check: 4/9 has no hand-written claim). Results in `leanchecker-replay-4-9.tar.xz` (sha256
`4646e5c9bebf7be72bb2c237c4fdbb353a4c8ecf0eb98de7040d58178dde19a7`) of the release below.

## Replay of 24/49 (checker 4) with `leanchecker`

On 2026-12-04/05 the oleans of run 46589969677 (commit `d18d4f7`; artifacts `al-0` … `al-63`,
72 486 `K` oleans, `asm-0` … `asm-11`, 436 `A` oleans, and `Final.lean` from `gen`, sha256
`05cfef6e…` as above) were replayed on a rented 128-thread EPYC 7B12 (vast.ai) with the toolchain
`leanprover/lean4:v4.36.0` and the library built there from `main`, one `leanchecker` process per
module: all 72 486 `K` modules (96 at a time; 1 942 process-hours, longest 243 s) and all 436 `A`
modules passed (status 0). `Final` compiled with `lean -o` (18 s, 28.9 GB peak memory; Final.olean
sha256 `471e647e9a5960cbba833c8fff039aa4a90154fd5ee0e4393d95e9c0aa7e768d`), was replayed with
`leanchecker` (status 0, 46 s, 28.3 GB), and the claim check file (`claim_check :
Claims.paperNum_24_49 := long_stopping_AL_24_49_paper_num` with its axiom audit) compiled with an
empty log. Unlike the earlier rented container, this one allowed enough memory maps for `Final`.
The first two attempts at the `Final` steps failed before running Lean (`/usr/bin/time` was not
installed, then the toolchain was not on `PATH`); the third passed. The result files, the
nonempty logs and the scripts are in `leanchecker-replay-24-49.tar.xz` (sha256
`40c33371a453f63f9e38df0cab2a31e3650bea5e4bc2208bc781d5b29f9ff0d9`) of the release below.

## Axiom audit of eight checker 4 runs with `alcheck` (retroactive)

`alcheck` (`scripts/ALCheck.lean`) first took the stored axiom list of an imported constant from
whichever imported olean stored one last: a generated olean could store an entry for a constant of
another module, e.g. `sorryAx ↦ []`, and a module importing it could then use `sorry` unnoticed
(shown in a test on the `4/9` oleans: `leanchecker`, the `#guard_msgs` audit of a recompiled
`Final` and that `alcheck` all passed). The corrected version uses only the list stored by the
module that defines the constant, counts an imported axiom as itself, and prints `axioms=` on its
`OK` lines. On 2026-12-05/06 it audited, in classic form, the oleans that GitHub produced for the
checker 4 runs of all eight ratios checked so far (`K` oleans from the artifacts `al-*` of the
chunk run, `A` oleans and `Final.lean` from `asm-*` and `gen` of the assembly run; artifact zips
checked against GitHub's digests; `Final` compiled locally; library `78c3327`, Mathlib `fc4f59e5`,
toolchain v4.36.0; `alcheck` binary sha256 `c93d31535e8f9120…`):

| ratio | `K` run | `A` run | `K` | `A` | modules OK | `Final.olean` sha256 | `alcheck` time |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4/9 | 47286902828 | 47286902828 | 1 | 2 | 4 | `dfd76997…` | 6 s |
| 28/59 | 46339250673 | 46339250673 | 538 | 8 | 548 | `ca8d2452…` | 55 s |
| 14/29 | 46343478655 | 46343478655 | 10 526 | 124 | 10 652 | `5c545934…` | 975 s |
| 15/31 | 46424372631 | 46458147570 | 11 105 | 134 | 11 241 | `950192ec…` | 1 199 s |
| 31/64 | 46359274933 | 46458167008 | 11 383 | 134 | 11 519 | `a014bedf…` | 1 217 s |
| 20/41 | 46384851014 | 46458186390 | 16 545 | 150 | 16 697 | `8e8636cd…` | 1 802 s |
| 22/45 | 46489185494 | 46489185494 | 29 982 | 230 | 30 214 | `eef3e15c…` | 3 274 s |
| 24/49 | 46589969677 | 46589969677 | 72 486 | 436 | 72 924 | `471e647e…` | 9 155 s |

("modules OK" counts `K`, `A`, `Final` and the claim check; 4/9 has no claim check.) Every module
printed `OK`, none `FAIL`; the closure of generated imports from `Final` (and the claim check) is
exactly the audited modules; the union of the axioms found is `propext`, `Classical.choice`,
`Quot.sound` for every ratio. The `Final.olean` hashes equal those of the `leanchecker` replays
above. Together with those replays, the chunk and assembly proofs of these runs are now checked
by the kernel outside GitHub and audited for axioms from their proof terms, not from the lists
stored in the downloaded oleans. Results, logs, the scripts and the `alcheck` sources (original,
corrected, diff) are in `alcheck-replay-8.tar.xz` (sha256
`75aa2aba8c8301bb3cfa1df79a1b417b0e0dce429fdc36367119d1a09987baca`), attached to the
release below.

The same correction in the module form of `alcheck` (as used by `scripts/al_replay.sh`) also has
to distinguish an axiom from a library theorem exported as an axiom (imports are loaded at the
exported level there): an imported axiom whose own module's stored list does not contain it is
such a theorem. Negative tests on an emulated `al.yml` run of `4/9` (module form, checkers 5 and 4;
`docs/overview.md`, Section 7.2): a `K` proof replaced by `sorryAx` with the stored lists kept, a
new axiom in `K00000`, an `A00000` proof replaced by `sorryAx`, and the latter with the entry
`sorryAx ↦ []` stored in all three parts of `K00000`: each passed `leanchecker` and `Final`'s
audits; `alcheck` rejected each (the earlier version accepted the last; the classic-form
correction alone rejected even the untampered modules, counting library theorems as axioms).

## Replay and axiom audit of 26/53 (checker 4)

The oleans of the 26/53 check were the local completion of 2026-12-07: `K` and `A` oleans from the
artifacts `al-*` of the chunk runs 47272232527 (37 shards) and 47359207703 (160 shards) and `asm-*`
of the assembly run 47613383306, `Final` compiled locally by `al_build.sh` (sha256
`922459ede7833b4c92c29d093bf57db508995f892fb070d3cb6e7a5df1015567`; recompiled with `lean -R gen`
to the same hash). The 160 checker markers all agree, the `K`/`A` olean names equal `modules.txt`
(181 281 and 1 020), and the generated sources equal `gen-47613383306.tar.xz` of the release below.
Library checkout `49875d7`, toolchain `leanprover/lean4:v4.36.0`.

* `alcheck` (2026-12-09, local machine, classic form; binary sha256 `c93d31535e8f9120…`, the same as
  in the eight-ratio audit above): 182 303 modules `OK` (181 281 `K`, 1 020 `A`, `Final`, the claim
  check), none `FAIL`; the closure of generated imports from `Final` and the claim check is exactly
  these modules; the union of axioms is `propext`, `Classical.choice`, `Quot.sound` (3 h 02 min).
  `alcheck-26-53.tar.xz` (sha256 `6b4045bb99955239ea31ba768eb836733b360f5bda241d0214b1f27afbc0db0d`).
* `leanchecker`, one process per module:
  * all 181 281 `K` modules on rented 64-core servers (Akash Network, 64 processes each, 2026-12-09/10;
    3 801 process-hours, about 14 USD);
  * the 1 020 `A` modules on the local machine (6 at a time, about 40 s and 6.3 GB each);
  * `Final` (68 s, 57 GB);
  * the claim check (`claim_check : Claims.paperNum_26_53 := long_stopping_AL_26_53_paper_num`
    with its `#guard_msgs` axiom audit), compiled and replayed.

  Every module returned status 0 with an empty log. Five server leases were closed by mistake
  during the run; their unfinished parts were re-run from scratch. The result files, the scripts
  and the sha256 of all 182 302 replayed oleans are in `leanchecker-replay-26-53.tar.xz` (sha256
  `7079e4a2d2ab4d9425a232954febe917096bf72da03886f13b0ef4b2b718e75b`).

With this, every ratio checked so far has its chunk and assembly proofs replayed by the kernel
outside GitHub and audited for axioms from the proof terms.

## Preparation for ratio 1/2

Streaming generation (`gen_al.py --sort`, `--plan`, `--shard`; `al_cert` in batches of 65 536
leaves; `al.yml` jobs `tree`, `costs`, `generate`, `chunks`, `assemble1`, `assemble`). The files
equal those of the whole-tree path byte for byte: compared on `4/9` and `28/59` for checkers 1–5
(classic and module form, several budgets, fan-ins and shard counts, one shard without modules),
and on the full `24/49` tree with 4 shards, against the old per-shard path (`--leaves`, `al_cert`,
`--only`):

| `24/49`, 4 shards (`kanon`) | result | peak memory, streaming | peak memory, whole tree |
| --- | --- | --- | --- |
| checker 5, module form | SAME, 17 810 files, 16 174 `K` | `--plan` 0.73 GB, `--shard` 24 MB, `al_cert x7` 135–140 MB | generate 10.3 GB, `--only` 7.1 GB, `--leaves` 4.4 GB, `al_cert` 5.4 GB |
| checker 4, module and classic form | SAME in both forms, 72 924 files, 72 486 `K` | `--plan` 0.40 GB, `--shard` 96 MB, `al_cert` 265 MB | generate 5.4 GB, `--only` 8.1 GB, `--leaves` 4.4 GB, `al_cert` 10.1 GB |

Times (checker 5): `--plan` 402 s instead of 757 s for the whole-tree generation, `--shard` 54–68 s
per shard instead of 225–327 s for `--only`, `al_cert x7` 573–625 s per shard on 7 threads. Checker 4: `--shard` 1 776–3 369 s per shard
(module form) against 2 013–3 594 s for `--only`, on a machine shared with other work.
Emulation of `al.yml` (every `run:` step of the workflow file, artifacts copied between job
directories; local machine, 6 CPUs, 2026-12-06, at the merge commit with the defaults below): `4/9`
checker 5 (2 shards, one without modules) and checker 4 (3 shards, two without modules), and
`28/59` checker 5 (4 shards; 144 chunk modules at the budget `3.4·10^6`, 121 at `4·10^6`; 20
assembly modules; emulated jobs 24 min, replay 16 min): tree, cost, generate, chunk, `assemble1` and assembly
jobs passed, including the marker and sums checks, the audits of `Final` and (28/59) the claim
check; `scripts/al_replay.sh` then passed on all oleans (`leanchecker` on every `K` and `A`
module, `alcheck` on every module).

Defaults: `checker = 5`, budget `3.4·10^6` (above); for the tree, `W0 = 10^6`
(`S2CAP=1 TREE="1000000 40" ./al_gpu 1 2 76 16 40 14 1`; the committed trees keep `W0 = 10^5`).
`al_gpu` splits tasks that do not fit the GPU into their children instead of running them on the
CPU reference (`GPU_SPLIT`, `GPU_SLOW_MS`, `GPU_SUMM_M`, parallel classes above `split`; output
unchanged). Pilot (RTX 3080 of `kanon`, 2026-12-05/06, every 200th of the 2 109 941 level-16
tasks at offsets 0 and 100, the 50 heaviest tasks separately, `GPU_SLOW_MS=3000`, 3 host threads):
no failure, no CPU fallback, `al_cert` reproduced the work of every leaf. Scaled to all tasks
(estimates, sampling error about ±3.5%):

| quantity | offset 0 | offset 100 |
| --- | --- | --- |
| leaves (below level 16) | 3.04·10^7 | 2.92·10^7 |
| kernel steps | 1.107·10^13 | 1.062·10^13 |
| checker 4 cost (`v3 + 2 scan`) | 8.72·10^11 | 8.37·10^11 |
| checker 5 cost (`1.33 ent + 0.92 nodes`) | 3.42·10^11 | 3.28·10^11 |
| GPU time of the sample | 441 s | 351 s (283 s with `GPU_SUMM_M=28`) |

Above level 16 (exact): 1 402 885 splits, 695 831 leaves. The 50 heaviest tasks: 1.06·10^10
kernel steps, 27 540 leaves in total. Estimates for the full run: about 16–25 GPU-hours on the
RTX 3080 for the tree; at 6.8 µs per checker 4 unit and runner (the `24/49` run) and 1.21–1.26
times that per checker 5 unit, about 750–820 runner-hours for the chunk jobs, about `10^5` chunk
modules.

### The 1/2 tree

Generated on the RTX 3080 of `kanon`, 2026-12-06 02:53 – 12-07 02:22 JST, by `scripts/al_gpu`
(commit `a1b5dd4`) with the defaults above, in 30 pieces (`OFFSET = k`, stride 30; piece 0 also
printed the levels below 16 and its task list equalled that of the pilot byte for byte); 23.5 h of
wall time, 15.7 GPU-hours, about 10.1 GB of host memory, no retry, hang or restart; every piece
`fail=0 overW0=0`, no CPU fallback, no missing or bad task.

| quantity | value |
| --- | --- |
| `S` / `L` lines | 15 404 905 / 30 809 812 (leaves down to level 27) |
| kernel steps (sum of the leaf work) | 10 965 592 094 899 |
| checker 4 cost (`v3 + 2 scan`) | 8.638·10^11 |
| checker 5 cost (`1.33 ent + 0.92 nodes`) | 3.388·10^11 |
| size | 3.87·10^9 bytes, 611 MB as xz (30 concatenated xz streams) |

Checks outside Lean: `al_cert` (x7 cost mode, `H = 2`) on all 30 pieces, `fail=0
work_mismatch=0`; a closure check (no duplicate class, every `S` with its 3 children, every class
above level 1 with an `S` parent, roots `S 1 1` and `S 2 1`, each of the 2 109 941 level-16 tasks
exactly once); the part below level 16 and 450 subtrees (400 random pilot tasks, the 50 heaviest)
equal those of the pilot.

At 611 MB the tree is too large for the repository: it is the asset `tree-1-2.txt.xz` of the
release `al-tree-1-2` (with the summary and the logs), named in `tree-1-2.txt.xz.release`; its
sha256 `dcab2672622337eaf9e8479fc3dacdb516108c804f150bb6567b66bf56963e3c` is committed in
`tree-1-2.txt.xz.sha256`, and `scripts/al_tree.sh` (the first step of the `al.yml` jobs that read the
tree) downloads it and checks the hash.

### The check of 1/2 (runs 48227102896 and 48613920585)

Checker 5, module form, budget `3.4·10^6`, 256 shards. The plan (generate job of each run):
`leaves=30809812 inner=15404905 work=338824029862 chunk_modules=134512 assembly_modules=3938
shards=256`.

- Run 48227102896 (commit `f1c969d`, `p=1 q=2 checker=5 shards=256 first=0 count=128`, no
  assembly; dispatched 2026-12-09 04:15 UTC): tree job 6 min, 16 cost jobs of 52–99 min (20.4
  runner-hours), generate 18 min, 128 chunk jobs of 119–232 min (386.9 runner-hours, at most 14 at
  a time; the first started 2026-12-09 06:54 UTC, the last 2026-12-10 10:57 UTC). The job
  `chunks (19, 3)` failed after 2.6 h when its runner lost communication with GitHub; the
  re-run of the failed job (attempt 2, 2026-12-10 14:40–18:09 UTC) passed, so all 128 shards
  0–127 have their `al-<shard>` artifacts and markers.
- Run 48613920585 (branch `al-1-2b`, commit `f14e544`; `p=1 q=2 checker=5 shards=256 first=128
  count=128 assemble=true runs=48227102896 asm_shards=32`; dispatched 2026-12-10 18:14 UTC).
  `f14e544` is `f1c969d` with `al.yml`, `scripts/al_build.sh`, `al_chunk_part.sh` and
  `al_shard.py` from `main` (cached parts and resume, the cancel fix, at most 24 jobs at a time);
  the Lean sources and the checker-key step are those of `f1c969d`, so the markers of both runs
  agree and the shards combine. 128 chunk jobs of 121–237 min (378.9 runner-hours,
  at most 24 at a time; the first started 2026-12-10 20:18 UTC). The job `chunks (204, 12)` failed
  after 3.8 h (2026-12-11 04:17–08:03 UTC) when its runner lost communication with GitHub; the
  re-run of the failed job (attempt 2, 14:07–14:54 UTC, 46 min, resuming from its cached parts)
  passed (382.7 runner-hours with the failed attempt). Then 32 `assemble1` jobs of 17–32 min
  (12.6 runner-hours, 14:54–15:41 UTC) and the assembly job (7 min): `Final`, its audit and the
  claim check; the assembly printed `all 256 shards were checked with this checker`. The run ended
  2026-12-11 15:47 UTC (conclusion success, 21 h 33 min wall time; 2 d 11 h 33 min from the
  dispatch of the first run).
  Log lines:

  ```
  AL assembly for T1_2 passed (axiom audit included)
  claim check for T1_2 passed: long_stopping_AL_1_2_paper_num proves Claims.paperNum_1_2 (axiom audit included)
  ```

The run proves `Collatz.LSA.long_stopping_AL_1_2`, `long_stopping_AL_1_2_paper` and
`long_stopping_AL_1_2_paper_num`, each with a `#guard_msgs` audit `[propext, Classical.choice,
Quot.sound]`, and `claim_check : Claims.paperNum_1_2`. In all: 256 chunk jobs, 386.9 + 378.9 = 765.8
runner-hours of chunk jobs. The oleans have not been replayed with `leanchecker` or audited with
`alcheck` yet.

## Assembly downloads and the account's egress limit (2026-12-06)

The `26/53` assembly run 47613383306 (commit `49875d7`, checker 4, classic form, 160 shards, 24
`assemble1` jobs) used the `K` oleans of run 47359207703: 160 artifacts `al-*` of 175–176 MB,
28.15 GB zipped (181 281 `K` modules, about 155 kB each). Every `assemble1` job and the final job
downloaded all of them (`gh run download -p 'al-*'` for the earlier run, `actions/download-artifact`
with `pattern: al-*` for the current one), about 25 × 28.15 ≈ 704 GB per attempt. With 13 jobs in
parallel the first attempt failed with `HTTP 503: Egress is over the account limit`, another with
a transient HTTP 502, and `fail-fast` cancelled the other jobs; the third attempt passed.
Commit `3db426e` added retries of the whole download; the measures below cut the volume.

On the `26/53` plan (its `modules.txt`), the longest-processing-time assignments of the `K`
modules to shards and of the bottom assembly modules to the `assemble1` jobs scatter the `K`
imports of every job over all 160 shards, so a job downloading only the shards it reads would still
download all of them. With contiguous ranges in `modules.txt` order for both assignments
(`scripts/al_shard.py`; an assembly module covers a subtree and imports neighbouring chunk
modules) a job reads 5–9 shards (mean 7.6; 183 shard downloads for the 24 jobs instead of 3 840),
at a load imbalance of 1.8% between the `assemble1` jobs (classes plus 4 000 per module; 0.3% with
the old rule) and 0.1% between the chunk shards. `al.yml` now uploads each shard's marker and sums
also as `alm-<shard>`, joins them in a `marks` job into one artifact `al-marks`, and
`scripts/al_asm_check.sh` downloads per run `al-marks`, checks every shard's marker, looks up the
shards of the `K` modules the job reads (`al_shard.py NEED`) in the sums files and downloads only
their `al-<shard>` (artifact ids from the REST API listing, each download retried up to 6 times
with a growing pause). In module form the final job reads no `K` olean (the emulations below
compiled `Final` and the claim check with none on disk); in classic form it reads all. Runs made
before this change (no `al-marks`, no `alm-*`) are downloaded whole, as before.

The final job also downloaded the `asm-*` artifacts with all five parts of every `A` olean; now
`asm-<job>` holds only the exported `.olean` (all that `Final` reads) and `asmx-<job>` the other
parts (for `scripts/al_replay.sh`).

Downloads of one assembly attempt (zipped; every assembly job also downloads `gen`):

| check | per `assemble1` job, before → now | final job, before → now | all jobs, before → now |
| --- | --- | --- | --- |
| `26/53` (checker 4, classic form, 160 shards, 24 jobs; `gen` 0.43 GB, `asm-*` 1.28 GB) | 28.6 GB → 1.3–2.0 GB (5–9 shards) | 29.9 GB → 29.9 GB | 716 GB → 72 GB |
| `1/2` (checker 5, module form, 256 shards, 12 jobs; estimate) | 3.7 GB → 0.4–0.5 GB (16–24 shards) | 8.4 GB → 0.7 GB | 53 GB → 7 GB |

`26/53`: measured artifact sizes; the "now" column is what the same check gives when its chunk
runs are made with this `al.yml` (the existing artifacts of run 47359207703 have no markers
artifact and would still be downloaded whole). `1/2`: from the `28/59` emulation below
(110 B of zipped exported `K` olean per leaf and about 1.8 kB per module, fitted with `4/9`;
`gen` 6.5 B, all `A` parts 151 B and their exported part 14 B per leaf; `al-marks` about 110 B per
`K` module), scaled to `3.1·10^7` leaves and `10^5` `K` modules: exported `K` oleans about
3.5 GB in all, `gen` 0.2 GB, `A` oleans 4.7 GB (exported 0.45 GB); shards per job from the `26/53`
plan cut into 256 shards and 12 jobs.

Emulation (`emu-fetch.py`: every step of `al.yml` including the artifact actions, on an artifact
store with a stand-in for the `gh api` calls; local machine, 6 CPUs): `28/59` checker 5, 4 shards
in two runs (`runs` = the first), 4 `assemble1` jobs, every 7th download failing once: the jobs read
the `K` oleans of 1, 2, 2 and 1 shards (3.6–7.1 MB instead of 14.5 MB), the final job none
(2.8 MB with `gen` and the exported `A` oleans, instead of 21 MB); `Final`, its audit and the claim
check passed, then `scripts/al_replay.sh` on all oleans. `4/9`: checker 5 (one run, a shard
without modules, an `assemble1` job without modules), checker 4 in two runs, checker 5 with a run
of the earlier `al.yml` (no markers artifact: downloaded whole) and a separate assembly-only
run, and checker 4 in classic form (the final job downloads every shard): all passed, each followed
by `al_replay.sh`. Negative tests (assembly jobs again on a copy of the store): with the artifact
`al-1` of the first `28/59` run deleted, the two `assemble1` jobs reading shard 1 stopped with
`run 101 has no artifact al-1`, the other two passed and the final job did not run (the same on
`4/9`); with a `K` olean deleted from its shard's artifact (`4/9`), the jobs stopped with
`missing K olean …`.

## Archived evidence

Actions artifacts expire after 7–30 days and run logs after 90 days. The `gen` artifacts, full
logs and run metadata of the runs 46339250673, 46343478655, 46254585172, 46267551598, 46424372631,
46359274933, 46379224610, 46384851014, 46458128976, 46458147570, 46458167008, 46458186390,
46489185494 (22/45), 46589969677 (24/49), 47286902828 (4/9), 47359207703 and 47613383306
(26/53),
the logs of the local 15/31 assembly and the `leanchecker` replay results of 14/29, of
15/31, 31/64, 20/41 and 22/45, of 4/9 and 28/59, and of 24/49, and the
log of the local 26/53 completion (`local-26-53-claim-check.tar.xz`), the `alcheck` audit of
the eight ratios (`alcheck-replay-8.tar.xz`), and the `alcheck` audit and `leanchecker` replay of
26/53 (`alcheck-26-53.tar.xz`, `leanchecker-replay-26-53.tar.xz`) are attached to the release
[`al-evidence-2026-12-01`](https://github.com/visvirial/collatz-conjecture-lean/releases/tag/al-evidence-2026-12-01)
(with `SHA256SUMS`). On 2026-12-09 `alcheck-replay-8.tar.xz`, `leanchecker-14-29.tar.xz` and
`leanchecker-replay-28-59.tar.xz` were replaced by copies in which local directory paths in the
logs are replaced by `/home/user/...` and `/tmp/session`; the file lists and all other content are
unchanged, and the hashes above and in `SHA256SUMS` are those of the new copies.

