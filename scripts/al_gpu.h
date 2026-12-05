// al_gpu.h: the contract between the GPU stage 1 (scripts/al_gpu.cu) and its host
// (scripts/al_gpu_host.c). See the comment at the top of scripts/al_gpu.cu.
#ifndef AL_GPU_H
#define AL_GPU_H

typedef unsigned long long u64;

#define TVN 40   // per-weight hints T_1..T_TVN kept per class (needs Lmax <= TVN + 1)
#define MAXLV 48 // levels below `split` in one task (needs Lmax - split + 2 <= MAXLV)
// Entries keep x mod 3^K3 (not x itself): the search reads x only mod 9, and one level (one odd
// move (2y - 1)/3) loses one power of 3, so x is right mod 3^(K3 - d) at task depth d, at least
// mod 9 (needs Lmax - split + 2 <= K3). 16 * 3^K3 < 2^64, so every y fits a u64 for any D.
#define K3 37
// D <= DMAXG: the mask has bit k - 1 for the exponent k of each odd move, k <= D. The mask is two
// u64 words {lo, hi} (bits 0..63, 64..127); for D <= 64 the GPU keeps only lo (16 B per arena
// entry, the old layout), for D > 64 both (24 B per entry). al_vec's own u128 entries (x < 3 * 2^k,
// shifted by up to 2^6 in a chain) bound D further: the host requires D <= DMAXV.
#define DMAXG 128
#define DMAXV 120

// One summary per class X of a task subtree (X open, or X closed at its own level), m <= mmax.
// w1rel: stage-1 work of tree(X) minus the root descent work of the task (the path ext works
// from the task root down to X, plus the whole subtree search below X when X is open).
// Tv: the per-weight hints of tree(X), Tv[v - 1] = T_v.
typedef struct {
  u64 r, w1rel;
  unsigned task;
  unsigned char m, flags; // flags: SF_CLOSED
  unsigned short pad;
  short Tv[TVN];
} Summ;
#define SF_CLOSED 1

// task input: the root frontier (weight m0 - 1) of class r mod 3^m0, entries {x mod 3^K3, mask}
// at xin/min/mhin[inOff .. inOff + n) (min: mask bits 0..63, mhin: bits 64..127, only for D > 64).
// mask: bit k_v - 1 for the k of the entry made by the v-th odd move. m0 = split for the tasks of
// the run; a task that does not fit the GPU is split into tasks at level m0 + 1 (see splitTasks in al_gpu_host.c).
typedef struct { u64 r, inOff; unsigned n, m0; } TaskIn;
typedef struct { unsigned flags, nsumm; u64 hw, classes; } TaskOut;
// TF_SLOW (always with TF_QUOTA): the task was stopped because it ran longer than GPU_SLOW_MS while
// at least half the blocks had no task left (GPU_SPLIT then splits it); TF_RETRY: rerun or split
enum { TF_FAIL = 1, TF_ARENA = 2, TF_QUOTA = 4, TF_OVF = 8, TF_SLOW = 16 };
#define TF_RETRY (TF_ARENA | TF_QUOTA | TF_SLOW)

// dmax[w]: useful(d, w, Tbig) <=> 1 <= d <= dmax[w]; dmax1[w] (<= dmax[w]): the same threshold for a
// chain child made at a node 2 mod 9 (Amano lookahead, see PRUNE in al_gpu.cu)
typedef struct { int P, Q, D, Lmax, split, mmax; int dmax[64]; int dmax1[64]; u64 P3[41]; u64 M3, P2M[DMAXG + 8]; u64 slowNs; } GParams;

#ifdef __cplusplus
extern "C" {
#endif
// All functions return 0 on success and nonzero on a CUDA error (message on stderr); they never exit.
// gpu_init allocates everything once (the mask width follows g->D: two words iff D > 64) (no allocation later): poolCap summaries, arenaTotal arena entries shared by all blocks (0: perBlock * blocks,
// capped by the free memory), inputs of up to tCap tasks with up to inCap frontier entries per launch.
int gpu_init(const GParams *g, u64 arenaTotal, u64 perBlock, int blocks, u64 poolCap, u64 inCap, int tCap);
// run nt tasks asynchronously with `blocks` blocks (arena per block = arenaTotal / blocks).
// mhin: the mask high words (read only when D > 64).
// returns 1 (nothing launched) if nt > tCap or nin > inCap, 2 on a CUDA error.
int gpu_launch(int nt, const TaskIn *t, const u64 *xin, const u64 *min, const u64 *mhin, u64 nin, int blocks);
// wait for the last launch; copy the per-task outputs (flags, nsumm = the summaries of the task in
// the pool). *cnt: the number of summaries emitted (> poolCap: the pool overflowed; the tasks
// concerned are flagged TF_QUOTA). *ms: kernel milliseconds.
int gpu_wait(TaskOut *out, int nt, u64 *cnt, double *ms);
// after gpu_wait: the n[i] summaries of task i to dst[off[i] .. off[i] + n[i]) (any order within a
// task), for each i with off[i] != ~0 (off increasing in i). dst: preferably from gpu_host_alloc.
int gpu_fetch(int nt, const u64 *off, const unsigned *n, Summ *dst);
Summ *gpu_host_alloc(u64 n); // pinned host memory (NULL on failure)
void gpu_host_free(Summ *p);
u64 gpu_arena_total(void);
int gpu_entry_bytes(void); // 16 (D <= 64) or 24
u64 gpu_pool_cap(void);
#ifdef __cplusplus
}
#endif
#endif
