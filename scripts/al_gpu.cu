// al_gpu.cu: GPU stage 1 for scripts/al_vec.c in TREE mode (same arguments, same output).
//
// Build (scripts/al_gpu.mk; on a host with CUDA, e.g. sm_86):
//   gcc -O3 -fopenmp -c scripts/al_gpu_host.c -o al_gpu_host.o
//   /usr/local/cuda/bin/nvcc -O3 -arch=sm_86 -Xcompiler -fopenmp scripts/al_gpu.cu al_gpu_host.o -o al_gpu
// CPU-only build of the same algorithm (no CUDA): gcc -O3 -fopenmp -DNOGPU scripts/al_gpu_host.c -o al_s1ref
//
// Usage, identical to al_vec:  TREE="W0 mmax" [OFFSET=o] ./al_gpu P Q D split Lmax Tbig sample
//   The stdout is the same set of lines as al_vec's (line order differs, as between two al_vec
//   runs), the `# done` line included (except time=). Without TREE, al_gpu runs al_vec's main.
//   Measured on an RTX 3080 + 4 CPU threads: 28/59 full tree ("28 59 60 11 40 420 1", TREE="100000 34")
//   105 s with S2CAP=1 (310 s without) vs 7610 s for al_vec on 28 threads, output identical.
//   W0: the committed trees (4/9 to 26/53) use W0 = 100000 and are regenerated with it. For large
//   trees (1/2) use W0 = 1000000: about 6x fewer leaves and smaller oleans for about the same kernel
//   work (data/al/PROVENANCE.md), e.g. S2CAP=1 TREE="1000000 40" ./al_gpu 1 2 76 16 40 14 1.
//   Env: GPU=0       stage 1 by the CPU reference (same records, one task per thread)
//        GPU_BLOCKS  resident blocks (default 4 per SM = 272)
//        GPU_ARENA_BLOCK arena entries (16 B, 24 B for D > 64) per block (default 600000: 2.6 GB for 272 blocks; the
//                    largest use seen is about 375K). GPU_ARENA: total entries instead (overrides).
//                    A task that overflows its arena is rerun with 4x fewer blocks (4x the arena).
//        GPU_REC     summary pool (104 B each, device + pinned host; default 8M = 832 MB). The pool
//                    is shared by one launch; the tasks that do not fit are relaunched (all blocks).
//        GPU_BATCH   max tasks per batch (default 1024); GPU_FILL (default 0.5): a batch is sized to
//                    fill about this fraction of the pool, from the average summaries per task so far
//        CHECK=n re-runs al_vec's stage 1 (frontier + cover) on every n-th tree node and compares
//                    T_v and the work; S2CAP=1 stops the stage-2 run of a node at W0 + 1 steps when
//                    only `work > W0` is needed (split nodes); DUMP=file writes all summaries.
//        PRUNE       (default 1; 0: off) Amano lookahead in stage 1 (GPU kernel, CPU reference refClass
//                    and al_vec's own stage-1 ext): a chain child made at a node y = 2 mod 9 is
//                    x' = 1 mod 3 in every lift, so it needs a doubling before its next odd move; it is
//                    dropped (and the chain stopped) when it can neither close nor have a useful child at
//                    the next level (dc > dmax1[w+1] = min(dmax[w+1], dmax[w+2] + Q - 2P)). Exact: only
//                    entries none of whose descendants can close are removed, the survivors keep their
//                    order, so every S/L line and the done fields except stage1= are unchanged; stage1=,
//                    time=, DUMP's w1 column, the stderr counters and the (arbitrary) line order change.
//                    Stage 2 (cover2, the kernel mirror) never prunes, nor does any child of weight
//                    >= Lmax (al_vec's frontier() goes past Lmax, where such children can still close).
//        PRUNE_H=h   (default 1; 0: same as PRUNE=0; up to 12) builds Amano's tables G_h (mod 3^(h+1))
//                    and asserts their lift maxima; h > 1 only costs build time: in the class DFS an
//                    entry is known only mod 3, where the deeper tables reduce to the depth-1 rule.
//        PRUNE_SELFTEST=1 checks the tables (DP vs DFS, lift invariance, closed forms), the rule
//                    against a direct simulation, and the prefix property; prints PASS/FAIL and exits.
//        HEARTBEAT=s (default 300; 0: off) one stderr line every s seconds: phase (gpu, gpu+retries,
//                    cpuref, stage2), batches, finished tasks and CPU-reference tasks; the tasks that
//                    do not fit the GPU are listed when they go to the CPU reference (stdout unchanged).
//        GPU_SPLIT   1 (and 2): a task that does not fit the GPU even after the retries (its
//                    DFS needs more than the whole arena with one block, or more summaries than the
//                    pool) is split into the tasks of its children one level deeper, which run on the
//                    GPU in turn (and are split again if needed); the host rebuilds the task's
//                    summaries from theirs (splitTasks in al_gpu_host.c), so the output is unchanged.
//                    With GPU_SPLIT=0 such a task gets its stage 1 from the CPU reference (one thread).
//        GPU_SPLIT   2 (the default): also split at once a task that overflows its block's arena
//                    (up to GPU_SPLIT_DEPTH levels below `split`, default 8; deeper ones are retried
//                    with fewer blocks) and the tasks of a launch that completes none of them because
//                    of the summary pool, or that are fewer than half the blocks (the GPU would be
//                    mostly idle), instead of retrying them with fewer blocks or alone (a lone
//                    task uses one SM: for 1/2 a heavy task would run for hours on 1/68 of the GPU).
//        GPU_ORDER   0 (default): the tasks by decreasing root frontier size; 1: increasing (for 1/2
//                    the heavy tasks have small root frontiers, so they start first); 2: task order.
//        GPU_SUMM_M=k the GPU returns summaries for the classes of level <= k only (default mmax); a
//                    deeper class that tree() reaches anyway is done by al_vec's tree() on the CPU
//                    (reported as missing=): same output, fewer summaries (for 1/2: k = 32).
//        GPU_SLOW_MS=t (default 0: off) a task that has run t ms while at least half the blocks have
//                    no task left is stopped (TF_SLOW) and, with GPU_SPLIT=2, split: its children then
//                    run on many blocks (a heavy 1/2 task alone on one block leaves the GPU idle).
//        GPU_INCAP   minimal input capacity of a launch in frontier entries (default 4000000).
//        GPU_VERBOSE=1 one stderr line per retry round.
//        TOPPAR=l    the classes above `split` are enumerated serially down to level l (default 10),
//                    below it in parallel (topFast in al_gpu_host.c; TOPCHECK=1 compares the task list
//                    with al_vec's top()). TASKS_OUT=file writes "index root n" for every task;
//                    TASKS_IN=file reads that list instead of enumerating (only when nothing above
//                    `split` is printed: OFFSET > 0, SKIP or ONLY; the file must be of the same P Q D
//                    split Lmax Tbig).
//        SKIP=file / ONLY=file: the tasks of the listed roots (level `split`) are not run / are the
//                    only ones run; in both cases nothing above `split` is printed.
//        ALSO=file   the tasks of the listed roots run too (besides every `sample`-th from OFFSET).
//   All GPU memory is allocated once at the start (about 3.5 GB by default). On any CUDA error
//   al_gpu does not exit: the remaining tasks get their stage 1 from the CPU reference instead.
//
// What the GPU does (soundness does not depend on it: hints only steer the kernel search, and
// every leaf is checked by the unchanged CPU kernel mirror cover2 of al_vec.c):
//   For a task (a non-closed class r mod 3^split) the stage 1 of al_vec's tree() at a node X is a
//   full search (band Tbig, no early exit) of X's subtree; X's hints T_v are the maximum over the
//   closed exts of the subtree of the closing path's entry deficits, its work is the descent work
//   plus the subtree work. One DFS of the task subtree gives these for every class X at once
//   (al_vec repeats the search at every split depth). The GPU runs one task per block: per class,
//   pass A counts, for each entry and j, the children (or the closing), the work and the best
//   closing entry (min max deficit, ties: largest index, as al_vec's ext); pass C writes the
//   children of the open j in al_vec's list order (block scan over the entries in reverse order).
//   Entries are {x (u64), mask}: the deficit list dl of al_vec is rebuilt from the mask
//   (dl[v] = P (pos_v + 1) - Q v), k = the top bit + 1, d = P k - Q w. x is kept mod 3^K3 (see
//   al_gpu.h): all decisions read x mod 9 only. The mask is one u64 word for D <= 64 (kernel
//   kTasks<false>, 16 B per arena entry) and two words {lo, hi} for 64 < D <= 120 (kTasks<true>,
//   24 B per entry, GPU_ARENA_BLOCK entries cost 1.5x the memory); the host uses u128 masks.
//   The host (al_gpu_host.c) turns the summaries into exactly al_vec's tree() decisions; tasks
//   with a failure (an empty or too deep open class) are rerun by al_vec's own tree() on the CPU;
//   tasks that do not fit the GPU resources even after the retries are split into deeper tasks
//   (GPU_SPLIT) or go to the CPU reference. A task's root level m0 (TaskIn.m0) is `split` for the
//   tasks of the run and deeper for the tasks of a split.
#include <cstdio>
#include <cstdlib>
#include <cub/block/block_scan.cuh>
#include "al_gpu.h"

#define BT 256

__constant__ int cP, cQ, cLmax, cSplit, cMmax;
__constant__ int cDmax[64], cDmax1[64];
__constant__ u64 cP3[41];
__constant__ u64 cM3, cP2M[DMAXG + 8]; // 3^K3 and 2^k mod 3^K3
__constant__ u64 cSlowNs; // GPU_SLOW_MS in ns (0: off)
__constant__ int cI0[9] = {0, 1, 0, 0, 1, 2, 0, 3, 0};

enum { CS_NONE = 0, CS_OPEN = 1, CS_CLOSED = 2 };

struct Lv {
  u64 r, pathWork, subWork;
  unsigned off, n;
  int nextj;
  unsigned coff[3], cn[3];
  u64 cwork[3];
  int cst[3];
};

typedef cub::BlockScan<u64, BT> Scan;
struct Sh {
  Lv lv[MAXLV];
  short tv[MAXLV][TVN];
  unsigned long long work[3], key[3];
  unsigned cnt[3];
  unsigned flags, tot, nsumm;
  u64 hw, classes;
  int go, task, base; // base: the task's root level m0
  u64 t0; // the task's start (globaltimer, ns)
  typename Scan::TempStorage scan;
};

__device__ __forceinline__ unsigned mod9(u64 x) {
  unsigned hi = (unsigned)(x >> 32), lo = (unsigned)x;
  return (4 * (hi % 9) + lo % 9) % 9; // 2^32 = 4 mod 9
}

// masks: {lo, hi} (bits 0..63, 64..127); W = false: D <= 64, hi is never stored (always 0)
__device__ __forceinline__ int topK(u64 lo, u64 hi) { return hi ? 128 - __clzll((long long)hi) : 64 - __clzll((long long)lo); }
__device__ __forceinline__ int pmOf(u64 lo, u64 hi) {
  int pm = 0, v = 0;
  while (lo) { int pos = __ffsll((long long)lo) - 1; lo &= lo - 1; v++; int dl = cP * (pos + 1) - cQ * v; if (dl > pm) pm = dl; }
  while (hi) { int pos = __ffsll((long long)hi) + 63; hi &= hi - 1; v++; int dl = cP * (pos + 1) - cQ * v; if (dl > pm) pm = dl; }
  return pm;
}
// the entry deficits dl[v] (v = 1..) of the mask into tv[v - 1]
__device__ __forceinline__ void dlOf(u64 lo, u64 hi, short *tv) {
  int v = 0;
  while (lo) { int pos = __ffsll((long long)lo) - 1; lo &= lo - 1; v++; tv[v - 1] = (short)(cP * (pos + 1) - cQ * v); }
  while (hi) { int pos = __ffsll((long long)hi) + 63; hi &= hi - 1; v++; tv[v - 1] = (short)(cP * (pos + 1) - cQ * v); }
}

// the chain of entry (x9, k) at weight w for digit j: returns the child count c (>= 0), or -1 if
// the entry closes; *i0o, *go: the first shift and the first chain step. A chain step at a node
// 8 mod 9 (g == 4) is kept while its child deficit is <= dm, one at a node 2 mod 9 (g == 2) while
// it is <= dm1 (Amano lookahead; dm1 = dm with PRUNE=0); the chain stops at the first failing step.
__device__ __forceinline__ int chainCount(unsigned x9, int k, int w, int j, int dm, int dm1, int *i0o, int *go) {
  int pm3 = (k & 1) ? 2 : 1;
  int u = (x9 + 3 * ((j * pm3) % 3)) % 9;
  if (u % 3 == 0) return 0;
  int i0 = cI0[u];
  int d0 = cP * k - cQ * w + i0 * cP;
  if (d0 + cP <= cQ) return -1;
  int y9 = (u << i0) % 9;
  int g = y9 == 2 ? 2 : 4;
  *i0o = i0; *go = g;
  int dd = d0 + cP - cQ, c = 0;
  while (dd <= (g == 2 ? dm1 : dm)) { c++; dd += g * cP; g = 6 - g; }
  return c;
}

__device__ void emitSumm(Sh &sh, Summ *pool, u64 cap, unsigned long long *poolCnt, int task, u64 r, int m,
                         u64 w1rel, int flags, const short *tv) {
  unsigned long long idx = atomicAdd(poolCnt, 1ULL);
  if (idx >= cap) { sh.flags |= TF_QUOTA; return; }
  sh.nsumm++;
  Summ *s = &pool[idx];
  s->r = r; s->w1rel = w1rel; s->task = task; s->m = (unsigned char)m; s->flags = (unsigned char)flags; s->pad = 0;
  for (int v = 0; v < TVN; v++) s->Tv[v] = tv[v];
}

// expand the class at level d: records for j = 0..2, child frames of the open j (compacted to the
// class's own arena position, j = 0 first)
template <bool W>
__device__ void expand(Sh &sh, int d, u64 *X, u64 *M, u64 *MH, u64 E, Summ *pool, u64 cap, unsigned long long *poolCnt) {
  int tid = threadIdx.x;
  Lv &L = sh.lv[d];
  const unsigned off = L.off, n = L.n;
  const int w = sh.base - 1 + d, m = sh.base + d;
  const int dm = cDmax[w + 1], dm1 = cDmax1[w + 1];
  if (tid < 3) { sh.work[tid] = 0; sh.key[tid] = ~0ULL; sh.cnt[tid] = 0; }
  __syncthreads();
  // pass A
  u64 wk[3] = {0, 0, 0}, key[3] = {~0ULL, ~0ULL, ~0ULL};
  unsigned cc[3] = {0, 0, 0};
  for (unsigned i = tid; i < n; i += BT) {
    u64 mk = M[off + i], mh = W ? MH[off + i] : 0;
    unsigned x9 = mod9(X[off + i]);
    int k = topK(mk, mh);
    int pm = -1;
#pragma unroll
    for (int j = 0; j < 3; j++) {
      int i0, g;
      int c = chainCount(x9, k, w, j, dm, dm1, &i0, &g);
      if (c < 0) {
        wk[j] += 2;
        if (pm < 0) pm = pmOf(mk, mh);
        u64 kk = ((u64)pm << 32) | (u64)(n - 1 - i);
        if (kk < key[j]) key[j] = kk;
      } else { wk[j] += c + 2; cc[j] += c; }
    }
  }
#pragma unroll
  for (int j = 0; j < 3; j++) {
    for (int o = 16; o > 0; o >>= 1) {
      wk[j] += __shfl_down_sync(0xffffffffu, wk[j], o);
      cc[j] += __shfl_down_sync(0xffffffffu, cc[j], o);
      u64 ok = __shfl_down_sync(0xffffffffu, key[j], o);
      if (ok < key[j]) key[j] = ok;
    }
    if ((tid & 31) == 0) {
      if (wk[j]) atomicAdd(&sh.work[j], (unsigned long long)wk[j]);
      if (cc[j]) atomicAdd(&sh.cnt[j], cc[j]);
      if (key[j] != ~0ULL) atomicMin(&sh.key[j], (unsigned long long)key[j]);
    }
  }
  __syncthreads();
  if (tid == 0) {
    sh.classes++;
    unsigned top = off + n, tot = 0;
    for (int j = 0; j < 3; j++) {
      L.cwork[j] = sh.work[j]; L.subWork += sh.work[j];
      L.cst[j] = CS_NONE; L.cn[j] = 0; L.coff[j] = top + tot;
      if (sh.key[j] != ~0ULL) {
        L.cst[j] = CS_CLOSED;
        unsigned best = n - 1 - (unsigned)(sh.key[j] & 0xffffffffu);
        short ctv[TVN];
        for (int v = 0; v < TVN; v++) ctv[v] = 0;
        dlOf(M[off + best], W ? MH[off + best] : 0, ctv);
        for (int q = 0; q < TVN; q++) if (ctv[q] > sh.tv[d][q]) sh.tv[d][q] = ctv[q];
        if (m + 1 <= cMmax) emitSumm(sh, pool, cap, poolCnt, sh.task, L.r + (u64)j * cP3[m], m + 1, L.pathWork + sh.work[j], SF_CLOSED, ctv);
      } else if (sh.cnt[j] == 0 || w + 1 >= cLmax) {
        sh.flags |= TF_FAIL;
      } else {
        L.cst[j] = CS_OPEN; L.cn[j] = sh.cnt[j]; tot += sh.cnt[j];
      }
    }
    if ((u64)top + tot > E) sh.flags |= TF_ARENA;
    if ((u64)top + tot > sh.hw) sh.hw = (u64)top + tot;
    sh.tot = tot;
  }
  __syncthreads();
  if (sh.flags || sh.tot == 0) return;
  // pass C: children in al_vec's order (entries n-1 .. 0, chain order within an entry)
  const unsigned top = off + n, tot = sh.tot;
  int op[3]; unsigned co[3];
#pragma unroll
  for (int j = 0; j < 3; j++) { op[j] = L.cst[j] == CS_OPEN; co[j] = L.coff[j]; }
  unsigned carry[3] = {0, 0, 0};
  const u64 M21 = (1ULL << 21) - 1;
  for (unsigned b = 0; b < n; b += BT) {
    unsigned t = b + tid;
    bool valid = t < n;
    unsigned i = n - 1 - t;
    u64 x = 0, mk = 0, mh = 0; int k = 0; unsigned x9 = 0;
    int c[3] = {0, 0, 0}, i0s[3] = {0, 0, 0}, gs[3] = {0, 0, 0};
    if (valid) {
      x = X[off + i]; mk = M[off + i]; if (W) mh = MH[off + i]; x9 = mod9(x); k = topK(mk, mh);
#pragma unroll
      for (int j = 0; j < 3; j++) if (op[j]) { int cj = chainCount(x9, k, w, j, dm, dm1, &i0s[j], &gs[j]); c[j] = cj > 0 ? cj : 0; }
    }
    u64 v = (u64)c[0] | ((u64)c[1] << 21) | ((u64)c[2] << 42), pre, agg;
    Scan(sh.scan).ExclusiveSum(v, pre, agg);
    if (valid) {
#pragma unroll
      for (int j = 0; j < 3; j++) {
        if (!c[j]) continue;
        unsigned pos = co[j] + carry[j] + (unsigned)((pre >> (21 * j)) & M21);
        // y = (x + 3 j 2^k) 2^i0 mod 3^K3 (x < 3^K3, 16 * 3^K3 < 2^64)
        u64 y = ((x + (u64)(3 * j) * cP2M[k]) % cM3 << i0s[j]) % cM3;
        int kk = k + i0s[j], g = gs[j];
        for (int q = 0; q < c[j]; q++) {
          // unreachable (k <= D by useful(); the host asserts D <= 64 for W = false, D <= DMAXG).
          // If it were hit, c[j] stays counted and the remaining child slots stay unwritten,
          // but TF_OVF makes the host discard this task's output, so they are never read.
          if (kk > (W ? DMAXG : 64) - 1) { atomicOr(&sh.flags, (unsigned)TF_OVF); break; }
          u64 xc = (2 * y - 1) / 3; // y = 2 mod 3: exact; the child x mod 3^(K3 - 1)
          X[pos + q] = xc;
          if (kk < 64) { M[pos + q] = mk | (1ULL << kk); if (W) MH[pos + q] = mh; }
          else { M[pos + q] = mk; MH[pos + q] = mh | (1ULL << (kk - 64)); }
          y = (y << g) % cM3; kk += g; g = 6 - g;
        }
      }
    }
#pragma unroll
    for (int j = 0; j < 3; j++) carry[j] += (unsigned)((agg >> (21 * j)) & M21);
    __syncthreads();
  }
  // compaction: [top, top + tot) -> [off, off + tot)
  if (tot <= n) {
    for (unsigned q = tid; q < tot; q += BT) { X[off + q] = X[top + q]; M[off + q] = M[top + q]; if (W) MH[off + q] = MH[top + q]; }
  } else {
    for (unsigned b = 0; b < tot; b += BT) {
      unsigned q = b + tid; u64 a = 0, bb = 0, bh = 0;
      if (q < tot) { a = X[top + q]; bb = M[top + q]; if (W) bh = MH[top + q]; }
      __syncthreads();
      if (q < tot) { X[off + q] = a; M[off + q] = bb; if (W) MH[off + q] = bh; }
    }
  }
  if (tid == 0) for (int j = 0; j < 3; j++) L.coff[j] -= n;
  __syncthreads();
}

template <bool W>
__global__ void __launch_bounds__(BT) kTasks(int nt, const TaskIn *__restrict__ tin, const u64 *__restrict__ xin,
                                             const u64 *__restrict__ min, const u64 *__restrict__ mhin, u64 *AX, u64 *AM,
                                             u64 *AMH, u64 E, Summ *pool, u64 cap,
                                             unsigned long long *poolCnt, unsigned *jobCnt, TaskOut *tout) {
  __shared__ Sh sh;
  int tid = threadIdx.x;
  u64 *X = AX + (u64)blockIdx.x * E, *M = AM + (u64)blockIdx.x * E, *MH = W ? AMH + (u64)blockIdx.x * E : 0;
  for (;;) {
    if (tid == 0) sh.task = (int)atomicAdd(jobCnt, 1u);
    __syncthreads();
    int task = sh.task;
    if (task >= nt) return;
    TaskIn ti = tin[task];
    if (tid == 0) {
      sh.flags = (u64)ti.n > E ? TF_ARENA : 0; sh.hw = ti.n; sh.classes = 0; sh.nsumm = 0;
      // the pool is already full: the task would be flagged at its first summary anyway
      if (*(volatile unsigned long long *)poolCnt >= cap) sh.flags |= TF_QUOTA;
      sh.base = (int)ti.m0;
      asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(sh.t0));
      Lv &L = sh.lv[0];
      L.r = ti.r; L.pathWork = 0; L.subWork = 0; L.off = 0; L.n = ti.n; L.nextj = 2;
    }
    for (int v = tid; v < TVN; v += BT) sh.tv[0][v] = 0;
    __syncthreads();
    if (!sh.flags) {
      for (unsigned q = tid; q < ti.n; q += BT) { X[q] = xin[ti.inOff + q]; M[q] = min[ti.inOff + q]; if (W) MH[q] = mhin[ti.inOff + q]; }
      __syncthreads();
      int d = 0;
      expand<W>(sh, 0, X, M, MH, E, pool, cap, poolCnt);
      // sh.flags is read only by tid 0 here (tid 0 is also its only writer outside expand); the
      // other threads follow sh.go, which tid 0 writes before and they read after the barrier
      // (go: 0 = class done, 1 = descend, 2 = stop on a flag)
      for (;;) {
        if (tid == 0) {
          if (!sh.flags && cSlowNs) { // GPU_SLOW_MS: stop a long task once half the blocks are idle
            u64 now; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(now));
            if (now - sh.t0 > cSlowNs) {
              unsigned jc = *(volatile unsigned *)jobCnt; // jc - nt blocks have found no task and exited
              if (jc >= (unsigned)nt && jc - (unsigned)nt >= gridDim.x / 2) sh.flags |= TF_QUOTA | TF_SLOW;
            }
          }
          if (sh.flags) sh.go = 2;
          else {
            Lv &L = sh.lv[d];
            int j = -1;
            while (L.nextj >= 0) { int jj = L.nextj--; if (L.cst[jj] == CS_OPEN) { j = jj; break; } }
            if (j >= 0) {
              Lv &C = sh.lv[d + 1];
              C.r = L.r + (u64)j * cP3[sh.base + d]; C.pathWork = L.pathWork + L.cwork[j]; C.subWork = 0;
              C.off = L.coff[j]; C.n = L.cn[j]; C.nextj = 2;
              sh.go = 1;
            } else {
              sh.go = 0;
              if (sh.base + d <= cMmax) emitSumm(sh, pool, cap, poolCnt, task, L.r, sh.base + d, L.pathWork + L.subWork, 0, sh.tv[d]);
              if (d > 0) sh.lv[d - 1].subWork += L.subWork;
            }
          }
        }
        __syncthreads();
        const int go = sh.go;
        if (go == 2) break;
        if (go == 1) {
          d++;
          for (int v = tid; v < TVN; v += BT) sh.tv[d][v] = 0;
          __syncthreads();
          expand<W>(sh, d, X, M, MH, E, pool, cap, poolCnt);
        } else {
          if (d == 0) break;
          for (int v = tid; v < TVN; v += BT) if (sh.tv[d][v] > sh.tv[d - 1][v]) sh.tv[d - 1][v] = sh.tv[d][v];
          d--;
          __syncthreads();
        }
      }
    }
    __syncthreads();
    if (tid == 0) { TaskOut o; o.flags = sh.flags; o.nsumm = sh.nsumm; o.hw = sh.hw; o.classes = sh.classes; tout[task] = o; }
    __syncthreads();
  }
}

// summaries of the tasks t0 <= t < t1 with off[t] != ~0 to out[off[t] - base + rank]
// (rank: arbitrary order within a task; the host sorts each task's summaries)
__global__ void kGather(const Summ *__restrict__ pool, u64 c, const u64 *__restrict__ off, int t0, int t1, u64 base,
                        unsigned *cursor, Summ *out) {
  for (u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x; i < c; i += (u64)gridDim.x * blockDim.x) {
    int t = (int)pool[i].task;
    if (t < t0 || t >= t1 || off[t] == ~0ULL) continue;
    unsigned r = atomicAdd(&cursor[t], 1u);
    out[off[t] - base + r] = pool[i];
  }
}

// ---- host wrappers (no exit on errors: every call returns nonzero and the host falls back to the CPU) ----
#define CR(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "al_gpu: CUDA %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); return 2; } } while (0)
static u64 *dAX, *dAM, *dAMH, *dXin, *dMin, *dMHin, *dOff, gArena, gInCap, gLastCnt;
static int gWide, gEB; // two mask words (D > 64); bytes per arena entry (16 or 24)
static Summ *dPool, *dScratch; static u64 gPoolCap, gScratchCap;
static unsigned *dCursor;
static unsigned long long *dPoolCnt; static unsigned *dJob;
static TaskIn *dTin; static TaskOut *dTout; static int gTcap;
static cudaEvent_t ev0, ev1;

extern "C" u64 gpu_arena_total(void) { return gArena; }
extern "C" int gpu_entry_bytes(void) { return gEB; }
extern "C" u64 gpu_pool_cap(void) { return gPoolCap; }
extern "C" Summ *gpu_host_alloc(u64 n) { void *p = 0; if (cudaMallocHost(&p, sizeof(Summ) * (n ? n : 1)) != cudaSuccess) return 0; return (Summ *)p; }
extern "C" void gpu_host_free(Summ *p) { if (p) cudaFreeHost(p); }

extern "C" int gpu_init(const GParams *g, u64 arenaTotal, u64 perBlock, int blocks, u64 poolCap, u64 inCap, int tCap) {
  CR(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
  CR(cudaFree(0));
  CR(cudaMemcpyToSymbol(cP, &g->P, sizeof(int))); CR(cudaMemcpyToSymbol(cQ, &g->Q, sizeof(int)));
  CR(cudaMemcpyToSymbol(cLmax, &g->Lmax, sizeof(int))); CR(cudaMemcpyToSymbol(cSplit, &g->split, sizeof(int)));
  CR(cudaMemcpyToSymbol(cMmax, &g->mmax, sizeof(int)));
  CR(cudaMemcpyToSymbol(cDmax, g->dmax, sizeof(int) * 64)); CR(cudaMemcpyToSymbol(cDmax1, g->dmax1, sizeof(int) * 64));
  CR(cudaMemcpyToSymbol(cP3, g->P3, sizeof(u64) * 41));
  CR(cudaMemcpyToSymbol(cM3, &g->M3, sizeof(u64))); CR(cudaMemcpyToSymbol(cSlowNs, &g->slowNs, sizeof(u64))); CR(cudaMemcpyToSymbol(cP2M, g->P2M, sizeof(u64) * (DMAXG + 8)));
  gWide = g->D > 64; gEB = gWide ? 24 : 16;
  gPoolCap = poolCap;
  CR(cudaMalloc(&dPool, sizeof(Summ) * poolCap));
  CR(cudaMalloc(&dPoolCnt, 8)); CR(cudaMalloc(&dJob, 4));
  gInCap = inCap ? inCap : 1; CR(cudaMalloc(&dXin, 8 * gInCap)); CR(cudaMalloc(&dMin, 8 * gInCap));
  if (gWide) CR(cudaMalloc(&dMHin, 8 * gInCap));
  gTcap = tCap > 0 ? tCap : 1; CR(cudaMalloc(&dTin, sizeof(TaskIn) * gTcap)); CR(cudaMalloc(&dTout, sizeof(TaskOut) * gTcap));
  CR(cudaMalloc(&dOff, sizeof(u64) * gTcap)); CR(cudaMalloc(&dCursor, sizeof(unsigned) * gTcap));
  size_t fr, tt; CR(cudaMemGetInfo(&fr, &tt));
  const u64 reserve = 256ULL << 20, avail = fr > reserve ? (fr - reserve) / gEB : 0;
  if (!arenaTotal) {
    arenaTotal = perBlock * (u64)blocks;
    if (arenaTotal > avail) {
      fprintf(stderr, "al_gpu: WARNING only %llu MiB of GPU memory free: arena %llu entries instead of %llu (%llu per block)\n",
              (u64)(fr >> 20), avail, arenaTotal, avail / blocks);
      arenaTotal = avail;
    }
  }
  if (arenaTotal < (u64)blocks) { fprintf(stderr, "al_gpu: GPU arena too small\n"); return 2; }
  gArena = arenaTotal;
  // one allocation: X, then M (then MH if wide). Between launches it is the scratch of the summary gather.
  CR(cudaMalloc(&dAX, gEB * arenaTotal)); dAM = dAX + arenaTotal; dAMH = gWide ? dAM + arenaTotal : 0;
  dScratch = (Summ *)dAX; gScratchCap = gEB * arenaTotal / sizeof(Summ);
  if (gScratchCap < poolCap) { CR(cudaMalloc(&dScratch, sizeof(Summ) * poolCap)); gScratchCap = poolCap; }
  CR(cudaEventCreate(&ev0)); CR(cudaEventCreate(&ev1));
  return 0;
}

extern "C" int gpu_launch(int nt, const TaskIn *t, const u64 *xin, const u64 *min, const u64 *mhin, u64 nin, int blocks) {
  if (nt > gTcap || nin > gInCap) return 1;
  CR(cudaMemcpy(dXin, xin, 8 * nin, cudaMemcpyHostToDevice));
  CR(cudaMemcpy(dMin, min, 8 * nin, cudaMemcpyHostToDevice));
  if (gWide) CR(cudaMemcpy(dMHin, mhin, 8 * nin, cudaMemcpyHostToDevice));
  CR(cudaMemcpy(dTin, t, sizeof(TaskIn) * nt, cudaMemcpyHostToDevice));
  CR(cudaMemset(dPoolCnt, 0, 8)); CR(cudaMemset(dJob, 0, 4));
  u64 E = gArena / blocks;
  CR(cudaEventRecord(ev0));
  if (gWide) kTasks<true><<<blocks, BT>>>(nt, dTin, dXin, dMin, dMHin, dAX, dAM, dAMH, E, dPool, gPoolCap, dPoolCnt, dJob, dTout);
  else kTasks<false><<<blocks, BT>>>(nt, dTin, dXin, dMin, dMHin, dAX, dAM, dAMH, E, dPool, gPoolCap, dPoolCnt, dJob, dTout);
  CR(cudaGetLastError());
  CR(cudaEventRecord(ev1));
  return 0;
}

extern "C" int gpu_wait(TaskOut *out, int nt, u64 *cntOut, double *ms) {
  CR(cudaEventSynchronize(ev1));
  CR(cudaGetLastError());
  float f; CR(cudaEventElapsedTime(&f, ev0, ev1)); *ms = f;
  unsigned long long cnt; CR(cudaMemcpy(&cnt, dPoolCnt, 8, cudaMemcpyDeviceToHost));
  CR(cudaMemcpy(out, dTout, sizeof(TaskOut) * nt, cudaMemcpyDeviceToHost));
  gLastCnt = cnt < gPoolCap ? cnt : gPoolCap;
  *cntOut = cnt;
  return 0;
}

// after gpu_wait: the summaries of task i (n[i] of them) to dst[off[i] ..], for off[i] != ~0
// (gathered per task on the GPU, in chunks of tasks that fit the scratch, then one D2H per chunk)
extern "C" int gpu_fetch(int nt, const u64 *off, const unsigned *n, Summ *dst) {
  if (nt > gTcap) return 1;
  CR(cudaMemcpy(dOff, off, sizeof(u64) * nt, cudaMemcpyHostToDevice));
  CR(cudaMemset(dCursor, 0, sizeof(unsigned) * nt));
  for (int t0 = 0; t0 < nt;) {
    while (t0 < nt && (off[t0] == ~0ULL || !n[t0])) t0++;
    if (t0 == nt) break;
    u64 base = off[t0], end = base;
    int t1 = t0;
    for (; t1 < nt; t1++) {
      if (off[t1] == ~0ULL || !n[t1]) continue;
      if (off[t1] + n[t1] - base > gScratchCap) break; // n[t] <= poolCap <= gScratchCap: t1 > t0 here
      end = off[t1] + n[t1];
    }
    kGather<<<512, 256>>>(dPool, gLastCnt, dOff, t0, t1, base, dCursor, dScratch);
    CR(cudaGetLastError());
    CR(cudaMemcpy(dst + base, dScratch, sizeof(Summ) * (end - base), cudaMemcpyDeviceToHost));
    t0 = t1;
  }
  return 0;
}
