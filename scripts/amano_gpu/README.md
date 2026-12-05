# amano_gpu: GPU re-run of Amano's ratio-1/2 certificate search

`amano_gpu` is a CUDA re-implementation of `make_cert.c` by K. Amano, the program behind
"σ∞(n) ≥ 6.9521 ln n for infinitely many n" (preprint, October 2021,
<https://ama.inf.gunma-u.ac.jp/~amano/paper/3x+1_Oct21.pdf>; code and data at
<https://gitlab.com/KazAmano/collatz>). It searches the same pruned inverse 3x+1 trees and
prints the same output. Every comparison below is byte for byte, apart from the two timestamped
`C` lines:

- the `F` lines, one per root vector:
  `F <#critical paths> L<max level> [counts for levels 15..39] <root index + 1>`;
- the final `C [..] sum` line;
- in verbose mode (`v`), every certificate line `numT l0 s0 h l 2l0`.

It does not produce a Lean proof. It reproduces Amano's computation independently and fast,
and it can regenerate any part of the verbose certificate on demand.
The Lean side is discussed in `docs/overview.md`.

## Files

| file | content |
|---|---|
| `amano_core.h` | host/device arithmetic and the single node-visit function (the rules of `make_cert.c`) |
| `amano_gpu.cu` | host driver and kernels |
| `amano_gpu.mk` | build (`make -f amano_gpu.mk`); `make -f amano_gpu.mk ref` builds Amano's `make_cert.c` unchanged |
| `gen_ex.c` | C port of Amano's `make_ex.py` (pruning tables `exX.txt`) |
| `run_blocks.sh` | resumable driver for a full run, split into blocks of 4096 roots |
| `check_full.py` | checks a full run (all blocks, root order, per-block sums) and compares the totals with Table 2 of the preprint |
| `cmp_f.sh`, `cmp_v.sh` | compare `F` lines plus the sum line, or the full verbose output, against `make_cert` |

Amano's own files are not copied here. Fetch `make_cert.c`, `make_ex.py` and `l15.txt` from his
repository. The md5 sums of the copies we used:

```
207ed63b27350a9d5c43049a21089b7a  make_cert.c
8403f6831a4adca8d1686b148d25e3af  make_ex.py
3fcbebab346a37572a9e3cc68042768d  l15.txt        (2,563,281 open vectors at level 15)
89de3786d8d8f92f9c496a9d4d423062  ex6.txt
ba6f05e83a0052206d3f1aededa48e41  ex10.txt
ca11582df237f280a2d804957878d3b5  ex14.txt
64a5eb9034ddf513653040f7ad38f9d2  ex16.txt       (308 MB, 28.7M lines)
```

`gen_ex X > exX.txt` reproduces `make_ex.py X` byte for byte:
- all of X = 6, 8, 10 and 14;
- the first 5.3M lines of X = 16.

The Python version needs about 99 minutes and 3.4 GB of memory for X = 16; `gen_ex` needs 11 s.

## Build and run

Requirements: CUDA 12 with CUB, sm_86 by default (edit `NVFLAGS` for other GPUs), and about
9 GB of GPU memory.

```
make -f amano_gpu.mk
for X in 6 10 14 16; do ./gen_ex $X > data/ex$X.txt; done      # gcc -O2 -o gen_ex gen_ex.c
AMANO_DATA_DIR=data ./amano_gpu start width [v]                 # same arguments as make_cert
```

Environment knobs:

| variable | meaning | default |
|---|---|---|
| `AMANO_DATA_DIR` | directory with `l15.txt` and `exX.txt` | `.` |
| `AMANO_INDEX_FILE` | process the listed root indices instead of a range | — |
| `AMANO_ITEMS` | item mode: one `s0 l0` per line, prints the terminal of each item | — |
| `AMANO_MEM_GB` | GPU memory budget (capped at 10) | 9 |
| `AMANO_VHOST_GB` | host memory budget for verbose output | 8 |
| `AMANO_BATCH` | roots per batch | 16384; 2048 with `v` |
| `AMANO_UNIT_NODES`, `AMANO_FORCE_SPLIT`, `AMANO_FILL` | work splitting (results do not depend on them) | — |
| `AMANO_DEVICE` | CUDA device | 0 |
| `AMANO_LOG_SEC`, `AMANO_STALL_SEC` | progress line period, stall warning | 30, 900 |
| `AMANO_SELFTEST=1` | arithmetic self-test against `unsigned __int128`, host and GPU | — |

Exit codes:
- 0: success.
- 1: bad input or table.
- 2: a guard fired. Stdout is then an exact prefix of the correct output, ending at a complete `F` line, with no `C [` trailer.
- 3: CUDA error.

## Design

Each queue item `(s0, l0)` of `make_cert.c` is a pure function of `(s0, l0)`. Its search is
a breadth-first walk of the pruned tree to depth `2 l0 - 2`, accepting the first node in breadth-first
order whose weight is at least half its depth, plus Amano's mod-27 grandchild rule at the last
depth.

- **Depth-first search.** A preorder depth-first search, with the `(2s-1)/3` child before the
  doubling child and keeping the smallest accepting depth, picks exactly the node that the
  breadth-first search picks. The GPU therefore runs one stackless depth-first search per item
  (or per unit, for split items) in registers. Going up uses the exact inverse moves and a
  path bitmask.
- **Integer representation.** A node value is held as `s = q·3^39 + r` with `r < 3^39`. All
  residues the rules need (mod 9, 27, 3^6, 3^10, 3^14, 3^16) are `r mod 3^j`. For levels up to 37,
  `q < 2^37`, so no 64-bit operation can wrap. A guard aborts at level 38 or above; Amano's maximum is 37.
- **Level by level.** Roots are processed in batches, one level at a time. Items of the same level
  cost almost the same, so one thread per item balances well. Heavy levels are first split
  breadth-first into units.
- **Merging and ordering.** The results are merged with integer `atomicMin` on
  (depth, lexicographic index) keys. Order-preserving compactions keep every array in
  `make_cert`'s queue order, so the output is the same for any batch size or split.
- **Resplitting.** If the open items of a batch do not fit in memory, the batch is discarded and
  rerun with half as many roots. Only complete batches are printed.

## Validation (2026-12-05, RTX 3090, CUDA 12.6)

All comparisons were against the unmodified `make_cert.c`. None differed.

- `F` lines and the sum line, with batch and split settings varied:
  - 3,200 roots spread over the whole range;
  - 2,000 consecutive roots from 1,000,000;
  - dense and random samples of 513, 103 and 1,500 roots;
  - two sets of heavy roots (10 and 9 roots, levels 35–36, up to 1.1M certificates per root);
  - command-line edge cases (width 0, negative width, the end of the range).
- Verbose output:
  - 1,500 random roots, 12.5M lines;
  - the 9 heaviest roots, 4.9M lines;
  - root 950000, 1.1M lines;
  - several ranges of 20 and 50 roots.
- Item mode: 7,484 items at levels 15–37, including the largest possible `s0` at every level.

## Performance

- About 2.0e10 tree nodes per second on one RTX 3090. That is about 610 times one core of the
  test machine (AMD EPYC 7K62), and 15 times all 64 of its threads running `make_cert`.
- The work per root is very uneven:
  - the median root needs 0.05 CPU-seconds and the 99th percentile 69;
  - root 950000 alone took 2,534 CPU-seconds in `make_cert` and 25 s on the GPU.
- The full run of 2,563,281 roots was estimated at about 35 GPU-hours on an RTX 3090. Results
  of the full run: see `docs/overview.md`.
