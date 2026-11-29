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

`gen_al.py --checker 2` (the default, and `checker: "2"` in `al.yml`) emits modules for version 2;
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
| `15-31` | 104 514 276 878 | 6 770 744 939 | 4 848 495 457 | 11 105 |

(budget and module costs in units of `v3steps + 2·scan`; all leaves `work_mismatch = 0`.)

Before any GitHub run, the `al.yml` jobs were simulated on a local machine (Ryzen 9 9950X, shared
with other work; every `run:` step executed verbatim, 4 cores and 4 `lean` processes per job):
`4/9` and `28/59` (4 shards) in full, including assemblies with the axiom audit, also from shard
oleans of two separate runs (identical generated modules and cache keys); `15/31` with 16 shards:
generate 675 s (artifact 91 MB, 11 105 chunk modules, 635 assembly modules), shards 0, 7 and 15
3901–4101 s each (of which 148–198 s for the certificates and modules of the shard), 569–570 MB of
oleans per shard. `long_stopping_AL_15_31` has not been checked.

## Files

| file | sha256 | commit |
| --- | --- | --- |
| `tree-4-9.txt.xz` | `192ecc253bba7d0f269e31c38d7cf723837ce95d68a170475599219145731baf` | `f33c17a` |
| `tree-28-59.txt.xz` | `af45f82d557912785638f96dff64731026e33566e89b985ebd7bbd1ae98267d3` | `45e2565` |
| `tree-14-29.txt.xz` | `84cf642ddeda754cf4a2d29c52a858114f158cc548d898e992d776a18c18ea78` | `b336bab` |
| `tree-15-31.txt.xz` | `0d769fd34f6b0d9d7f05063d69164b737ea26b3fc75dbadebc6a71ce7465a981` | this commit |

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

### Planned V3 re-check of 14/29 (not yet run)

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
all 596 `A` modules and `Final` itself and runs the `#guard_msgs` axiom audit, which also walks the
constants of the imported `K` proofs; and the checker is the independent V3 with certificates
(`V3.chunkN_sound'`) instead of v1. What stays trusted: the Lean toolchain and kernel, the Mathlib
oleans from `lake exe cache get`, that each chunk job really produced its `K` oleans with `lean -o`
(Lean does not re-check imported oleans; the `A` modules only check the types of the `K`
theorems), and GitHub's runners and artifact storage. The markers are not attestations: the job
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
(`K00100`, `K20000`, `K50000`, `K69000`) were checked with `lake env lean` (37-84 s each). The
whole check has not been run: `long_stopping_AL_15_31` is not proved.
