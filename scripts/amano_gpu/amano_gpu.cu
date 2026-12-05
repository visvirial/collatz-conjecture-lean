// amano_gpu.cu -- GPU re-implementation of K. Amano's make_cert.c certificate search
// ("sigma_inf(n) >= 6.9521 ln n for infinitely many n", 2021). Output on stdout is
// byte-identical to make_cert.c (except the two timestamped C lines); diagnostics go to stderr.
//
// Usage: amano_gpu start width [v]      (environment knobs: see README.md)
//
// Structure (README.md): roots are processed in batches; per batch a level loop
// l = 15, 16, ... handles all items of that level at once: (optional) breadth-first split
// into units, a persistent-thread stackless DFS per unit, an integer merge of the unit
// results into per-item (rank, lexicographic index) keys, per-root counting and an
// order-preserving compaction/expansion of the open items into the next level.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cstddef>
#include <ctime>
#include <cerrno>
#include <cmath>
#include <vector>
#include <string>
#include <atomic>
#include <algorithm>
#include <pthread.h>
#include <unistd.h>
#include <sys/time.h>
#include <cuda_runtime.h>
#include <cub/cub.cuh>
#include "amano_core.h"

#define L15N 2563281
#define LSTART 15
#define NLEV 25           /* levels 15..39 printed */
#define LMAXSUP 37        /* highest supported item level */
#define CMAX_GUARD 50000000ULL
#define KEY_INF (~0ULL)
#ifndef BS
#define BS 128   /* block size (tunable: -DBS=...) */
#endif
#ifdef AMANO_MINB
#define UNIT_LB __launch_bounds__(BS, AMANO_MINB)
#else
#define UNIT_LB __launch_bounds__(BS)
#endif

// ---------------------------------------------------------------- error handling
static void cuda_check(cudaError_t e, const char *what, int line) {
  if (e != cudaSuccess) {
    fprintf(stderr, "CUDA error %s at line %d (%s)\n", cudaGetErrorString(e), line, what);
    exit(3);
  }
}
#define CK(x) cuda_check((x), #x, __LINE__)
#define CKL() cuda_check(cudaGetLastError(), "kernel launch", __LINE__)

static double now_sec() { struct timeval tv; gettimeofday(&tv, NULL); return tv.tv_sec + 1e-6 * tv.tv_usec; }

static double env_d(const char *n, double def) { const char *s = getenv(n); return (s && *s) ? atof(s) : def; }
static long long env_ll(const char *n, long long def) { const char *s = getenv(n); return (s && *s) ? atoll(s) : def; }

// ---------------------------------------------------------------- device constants
__constant__ u64 cP3[41];

// device-wide status counters (one struct in device memory)
struct DevCnt {
  unsigned long long next_unit;   /* dynamic scheduling counter */
  unsigned long long units_done;  /* progress */
  unsigned long long nodes;       /* visited nodes (all kernels, cumulative) */
  unsigned long long n_acc;       /* expansion: accepts counted in the count pass */
  unsigned long long n_cand;      /* candidate list length */
  unsigned int guard_q;           /* q >= 2^40 seen */
  unsigned int guard_total;       /* per-root total >= CMax */
  unsigned int max_item_nodes;    /* max per-item visits (current level) */
  unsigned int pad;
};

// ---------------------------------------------------------------- DFS unit kernel
// Persistent threads. DIRECT: one unit per item, unit root = (s0, k=0, w=0), results
// written to the item arrays. Split: units are frontier nodes at depth k0; results to
// unit arrays (rank 255 = none), item_nodes accumulated atomically.
template <bool DIRECT>
__global__ void UNIT_LB kUnits(int l0, int k0, u64 nunits,
    const u64 *__restrict__ it_s0,                       /* DIRECT */
    const u32 *__restrict__ u_item, const u64 *__restrict__ u_q0, const u64 *__restrict__ u_r0,
    const u8 *__restrict__ u_w0, const u64 *__restrict__ item_key,   /* split */
    u64 *__restrict__ o_key, u64 *__restrict__ o_q, u64 *__restrict__ o_r, u8 *__restrict__ o_rank,
    u32 *__restrict__ item_nodes, AmTables T, DevCnt *cnt) {
  const int l2 = 2 * l0;
  const int NOBEST = 1 << 30;
  unsigned long long loc_units = 0, loc_nodes = 0;
  u64 u = atomicAdd(&cnt->next_unit, 1ULL);
  if (u >= nunits) return;
  u64 q, r, plo = 0, phi = 0, bq = 0, br = 0;
  int k, w, best;
  u32 nv = 0;
  bool fresh = true;
  // ---- unit initialisation
#define UNIT_INIT()                                                              \
  do {                                                                           \
    nv = 0; plo = 0; phi = 0; best = NOBEST; fresh = true;                       \
    if (DIRECT) { u64 s0 = it_s0[u]; q = s0 / AM_B; r = s0 % AM_B; k = 0; w = 0; } \
    else {                                                                       \
      q = u_q0[u]; r = u_r0[u]; w = u_w0[u]; k = k0;                             \
      u64 key = item_key[u_item[u]];                                             \
      if (key != KEY_INF) { best = (int)(key >> 40); if (k0 >= best) fresh = false; } \
    }                                                                            \
    if (q >= (1ULL << 40)) atomicOr(&cnt->guard_q, 1u);                          \
  } while (0)
  UNIT_INIT();
  const int best_init_dummy = 0; (void)best_init_dummy;
  // remember the item's expansion rank so that a unit only reports its own accepts
  int best0 = best;
  for (;;) {
    if (fresh) {
      nv++;
      // progress: publish every 2^20 visits so long units show up in the counters (the rest is added at unit end)
      if ((nv & 0xFFFFFu) == 0) atomicAdd(&cnt->nodes, 1ULL << 20);
#ifdef AMANO_DEBUG
      if (q >= (1ULL << 40)) atomicOr(&cnt->guard_q, 1u);
#endif
      u64 tq, tr;
      int res = am_visit(l0, k, w, q, r, T, tq, tr);
      if (res == V_ACCEPT) {
        best = k; bq = tq; br = tr; fresh = false;
      } else if ((res & V_STEP) && k + 1 < best) {
        if (k < 64) plo |= 1ULL << k; else phi |= 1ULL << (k - 64);
        am_stp(q, r); k++; w++;
      } else if ((res & V_DBL) && k + 1 < best) {
        am_dbl(q, r); k++;
      } else fresh = false;
    } else if (k == k0) {
      // ---- unit finished
      bool found = best < best0;
      if (DIRECT) {
        o_key[u] = found ? ((u64)best << 40) : KEY_INF;
        if (found) { o_q[u] = bq; o_r[u] = br; }
        item_nodes[u] = nv;
      } else {
        o_rank[u] = found ? (u8)best : (u8)255;
        if (found) { o_q[u] = bq; o_r[u] = br; }
        atomicAdd(&item_nodes[u_item[u]], nv);
      }
      if (found && bq >= (1ULL << 40)) atomicOr(&cnt->guard_q, 1u);
      loc_units++; loc_nodes += nv & 0xFFFFFu;
      if (loc_units >= 64) {
        atomicAdd(&cnt->units_done, loc_units); atomicAdd(&cnt->nodes, loc_nodes);
        loc_units = 0; loc_nodes = 0;
      }
      u = atomicAdd(&cnt->next_unit, 1ULL);
      if (u >= nunits) break;
      UNIT_INIT();
      best0 = best;
    } else {
      // ---- backtrack one edge
      k--;
      u64 word = (k < 64) ? plo : phi;
      if ((word >> (k & 63)) & 1ULL) {
        if (k < 64) plo &= ~(1ULL << k); else phi &= ~(1ULL << (k - 64));
        am_unstp(q, r); w--;
        // the parent was expanded (we came through its step child): its dbl child is next
        if (k + 1 < best && am_dbl_ok(k, l2, am_m27(r))) { am_dbl(q, r); k++; fresh = true; }
      } else {
        am_undbl(q, r);
      }
    }
  }
#undef UNIT_INIT
  if (loc_units) { atomicAdd(&cnt->units_done, loc_units); atomicAdd(&cnt->nodes, loc_nodes); }
}

// ---------------------------------------------------------------- expansion kernels
__global__ void kInitFrontier(u64 n, const u64 *__restrict__ s0, u32 *f_item, u64 *f_q, u64 *f_r, u8 *f_w) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  u64 s = s0[i];
  f_item[i] = (u32)i; f_q[i] = s / AM_B; f_r[i] = s % AM_B; f_w[i] = 0;
}

// count pass (no side effects except n_acc): children count per frontier node
__global__ void kExpCount(u64 n, int l0, int k, const u32 *__restrict__ f_item, const u64 *__restrict__ f_q,
                          const u64 *__restrict__ f_r, const u8 *__restrict__ f_w, const u64 *__restrict__ item_key,
                          u32 *cntv, AmTables T, DevCnt *cnt) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  u64 tq, tr;
  int res = am_visit(l0, k, f_w[i], f_q[i], f_r[i], T, tq, tr);
  u32 c = 0;
  if (res == V_ACCEPT) atomicAdd(&cnt->n_acc, 1ULL);
  else {
    u64 key = item_key[f_item[i]];
    // drop: the item already has an accept of rank < k (from an earlier pass; deterministic)
    bool drop = key != KEY_INF && (int)(key >> 40) < k;
    if (!drop) c = (u32)((res & V_STEP) ? 1 : 0) + (u32)((res & V_DBL) ? 1 : 0);
  }
  cntv[i] = c;
}

// write pass: accepts -> key/candidates; children written in order (step child first)
__global__ void kExpWrite(u64 n, int l0, int k, const u32 *__restrict__ f_item, const u64 *__restrict__ f_q,
                          const u64 *__restrict__ f_r, const u8 *__restrict__ f_w, const u32 *__restrict__ cntv,
                          const u32 *__restrict__ pos, u32 *g_item, u64 *g_q, u64 *g_r, u8 *g_w,
                          u64 *item_key, u32 *item_nodes, u32 *c_item, u64 *c_key, u64 *c_q, u64 *c_r,
                          AmTables T, DevCnt *cnt) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  u64 q = f_q[i], r = f_r[i], tq, tr;
  int w = f_w[i];
  u32 it = f_item[i];
  atomicAdd(&item_nodes[it], 1u);
  int res = am_visit(l0, k, w, q, r, T, tq, tr);
  if (res == V_ACCEPT) {
    u64 key = ((u64)k << 40) | i;
    atomicMin(&item_key[it], key);
    u64 c = atomicAdd(&cnt->n_cand, 1ULL);
    c_item[c] = it; c_key[c] = key; c_q[c] = tq; c_r[c] = tr;
    if (tq >= (1ULL << 40)) atomicOr(&cnt->guard_q, 1u);
    return;
  }
  if (cntv[i] == 0) return;
  u64 p = pos[i];
  if (res & V_STEP) {
    u64 a = q, b = r; am_stp(a, b);
    g_item[p] = it; g_q[p] = a; g_r[p] = b; g_w[p] = (u8)(w + 1); p++;
  }
  if (res & V_DBL) {
    u64 a = q, b = r; am_dbl(a, b);
    g_item[p] = it; g_q[p] = a; g_r[p] = b; g_w[p] = (u8)w;
  }
}

// ---------------------------------------------------------------- merge kernels
__global__ void kMergeUnitsMin(u64 n, const u32 *__restrict__ u_item, const u8 *__restrict__ u_rank, u64 *item_key) {
  u64 u = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (u >= n) return;
  u8 rk = u_rank[u];
  if (rk != 255) atomicMin(&item_key[u_item[u]], ((u64)rk << 40) | u);
}
__global__ void kMergeUnitsTerm(u64 n, const u32 *__restrict__ u_item, const u8 *__restrict__ u_rank,
                                const u64 *__restrict__ u_q, const u64 *__restrict__ u_r, const u64 *__restrict__ item_key,
                                u64 *it_q, u64 *it_r) {
  u64 u = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (u >= n) return;
  u8 rk = u_rank[u];
  if (rk == 255) return;
  u32 it = u_item[u];
  if (item_key[it] == (((u64)rk << 40) | u)) { it_q[it] = u_q[u]; it_r[it] = u_r[u]; }
}
__global__ void kMergeCands(u64 n, const u32 *__restrict__ c_item, const u64 *__restrict__ c_key, const u64 *__restrict__ c_q,
                            const u64 *__restrict__ c_r, const u64 *__restrict__ item_key, u64 *it_q, u64 *it_r) {
  u64 c = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (c >= n) return;
  u32 it = c_item[c];
  if (item_key[it] == c_key[c]) { it_q[it] = c_q[c]; it_r[it] = c_r[c]; }
}

// ---------------------------------------------------------------- level advance kernels
// per-item: cert flag, open flag, per-root counters (warp-aggregated), max per-item visits
__global__ void kCount(u64 n, int l, const u32 *__restrict__ it_root, const u64 *__restrict__ item_key,
                       const u32 *__restrict__ item_nodes, u32 *f_open, u32 *f_cert, u32 *rcert, u8 *rlast,
                       unsigned long long *rtotal, DevCnt *cnt) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  bool valid = i < n;
  u32 root = valid ? it_root[i] : 0xFFFFFFFFu;
  bool cert = valid && item_key[i] != KEY_INF;
  u32 nodes = valid ? item_nodes[i] : 0u;
  if (valid) { f_open[i] = cert ? 0u : 1u; f_cert[i] = cert ? 1u : 0u; }
  u32 mx = __reduce_max_sync(0xFFFFFFFFu, nodes);
  unsigned lane = threadIdx.x & 31;
  if (lane == 0 && mx) atomicMax(&cnt->max_item_nodes, mx);
  unsigned grp = __match_any_sync(0xFFFFFFFFu, root);
  unsigned cm = __ballot_sync(0xFFFFFFFFu, cert) & grp;
  if (valid && lane == (unsigned)(__ffs(grp) - 1)) {
    if (cm) atomicAdd(&rcert[root * NLEV + (l - LSTART)], (u32)__popc(cm));
    rlast[root] = (u8)l;
    unsigned long long t = atomicAdd(&rtotal[root], (unsigned long long)__popc(grp)) + __popc(grp);
    if (t >= CMAX_GUARD) atomicOr(&cnt->guard_total, 1u);
  }
}
__global__ void kExpand3(u64 n, u64 p3, const u32 *__restrict__ f_open, const u32 *__restrict__ pos,
                         const u32 *__restrict__ it_root, const u64 *__restrict__ it_s0, u32 *n_root, u64 *n_s0) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n || !f_open[i]) return;
  u64 p = 3ULL * pos[i];
  u32 rt = it_root[i]; u64 s = it_s0[i];
  n_root[p] = rt; n_s0[p] = s;
  n_root[p + 1] = rt; n_s0[p + 1] = s + p3;
  n_root[p + 2] = rt; n_s0[p + 2] = s + 2 * p3;
}
__global__ void kCompactCert(u64 n, const u32 *__restrict__ f_cert, const u32 *__restrict__ pos, const u32 *__restrict__ it_root,
                             const u64 *__restrict__ it_s0, const u64 *__restrict__ it_q, const u64 *__restrict__ it_r,
                             u32 *v_root, u64 *v_s0, u64 *v_q, u64 *v_r) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n || !f_cert[i]) return;
  u64 p = pos[i];
  v_root[p] = it_root[i]; v_s0[p] = it_s0[i]; v_q[p] = it_q[i]; v_r[p] = it_r[i];
}
__global__ void kFillKey(u64 n, u64 *key, u32 *nodes) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i < n) { key[i] = KEY_INF; nodes[i] = 0; }
}

// ---------------------------------------------------------------- self-test kernel
__device__ __host__ inline u64 splitmix(u64 x) {
  x += 0x9E3779B97F4A7C15ULL;
  x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
  return x ^ (x >> 31);
}
// returns number of failures (accumulated in *fails)
__device__ __host__ inline int selftest_one(u64 idx) {
  typedef unsigned __int128 u128;
  const u128 B = AM_B;
  u64 q = splitmix(2 * idx) & ((1ULL << 40) - 1);
  u64 r = splitmix(2 * idx + 1) % AM_B;
  int f = 0;
  u128 s = (u128)q * B + r;
  // residues
  if (am_m27(r) != (u32)(s % 27)) f++;
  if (r % AM_P16 != (u64)(s % AM_P16)) f++;
  if (r % AM_P14 != (u64)(s % AM_P14)) f++;
  // dbl / undbl
  { u64 a = q, b = r; am_dbl(a, b); u128 t = 2 * s; if ((u128)a * B + b != t || b >= AM_B) f++;
    am_undbl(a, b); if (a != q || b != r) f++; }
  // stp / unstp on s' = s adjusted to 2 mod 3
  { u64 rr = r - (r % 3) + 2; if (rr >= AM_B) rr -= 3;
    u128 ss = (u128)q * B + rr; u64 a = q, b = rr; am_stp(a, b);
    if ((u128)a * B + b != (2 * ss - 1) / 3 || b >= AM_B) f++;
    am_unstp(a, b); if (a != q || b != rr) f++; }
  return f;
}
__global__ void kSelftest(u64 n, unsigned long long *fails) {
  u64 i = blockIdx.x * (u64)blockDim.x + threadIdx.x;
  if (i >= n) return;
  int f = selftest_one(i);
  if (f) atomicAdd(fails, (unsigned long long)f);
}

// ---------------------------------------------------------------- table loading
static char *read_file(const std::string &fn, size_t &len) {
  FILE *fp = fopen(fn.c_str(), "rb");
  if (!fp) return NULL;
  fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
  char *buf = (char *)malloc(sz + 1);
  if (fread(buf, 1, sz, fp) != (size_t)sz) { fclose(fp); free(buf); return NULL; }
  fclose(fp); buf[sz] = 0; len = sz;
  return buf;
}
static inline bool parse_u64(const char *&p, const char *end, u64 &v) {
  while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
  if (p >= end || *p < '0' || *p > '9') return false;
  u64 x = 0; int nd = 0;
  while (p < end && *p >= '0' && *p <= '9') { x = x * 10 + (u64)(*p - '0'); p++; if (++nd > 19) return false; }
  v = x; return true;
}
static void tab_fail(const char *name, const char *why, long long a = -1) {
  fprintf(stderr, "table %s invalid: %s %lld\n", name, why, a); exit(1);
}
static u8 *load_table(const std::string &dir, int X, u64 nlines) {
  char name[32]; snprintf(name, sizeof name, "ex%d.txt", X);
  size_t len; char *buf = read_file(dir + "/" + name, len);
  if (!buf) tab_fail(name, "cannot read");
  u64 P = 1; for (int i = 0; i < X; i++) P *= 3;
  u8 *t = (u8 *)calloc(P, 1);
  const char *p = buf, *end = buf + len;
  u64 cntl = 0, prev = 0, key, val;
  for (;;) {
    const char *save = p;
    if (!parse_u64(p, end, key)) {
      p = save; while (p < end && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t')) p++;
      if (p != end) tab_fail(name, "parse error at line", (long long)cntl + 1);
      break;
    }
    if (!parse_u64(p, end, val)) tab_fail(name, "missing value at line", (long long)cntl + 1);
    if (key < 1 || key >= P || key % 3 == 0) tab_fail(name, "bad key", (long long)key);
    if (cntl > 0 && key <= prev) tab_fail(name, "keys not increasing at", (long long)key);
    if (val > (u64)(X - 1)) tab_fail(name, "bad value at key", (long long)key);
    t[key] = (u8)val; prev = key; cntl++;
  }
  if (cntl != nlines) tab_fail(name, "wrong line count", (long long)cntl);
  free(buf);
  return t;
}
static std::vector<u64> load_l15(const std::string &dir) {
  size_t len; char *buf = read_file(dir + "/l15.txt", len);
  if (!buf) tab_fail("l15", "cannot read");
  std::vector<u64> v; v.reserve(L15N);
  const char *p = buf, *end = buf + len;
  u64 x;
  for (;;) {
    const char *save = p;
    if (!parse_u64(p, end, x)) {
      p = save; while (p < end && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t')) p++;
      if (p != end) tab_fail("l15", "parse error at entry", (long long)v.size() + 1);
      break;
    }
    if (x >= 43046721ULL || x % 3 == 0) tab_fail("l15", "bad entry", (long long)x);
    v.push_back(x);
  }
  if (v.size() != L15N) tab_fail("l15", "wrong count", (long long)v.size());
  free(buf);
  return v;
}

// ---------------------------------------------------------------- global state
struct Prog {   // progress state shared with the watchdog thread
  std::atomic<int> phase{0}, level{0}, d{0};
  std::atomic<long long> batch{0}, nbatch{0}, ra{0}, rb{0}, roots_done{0}, n_items{0}, units_total{0};
  std::atomic<long long> units_base{0}, nodes_base{0};
  std::atomic<bool> stop{false};
};
static Prog G;
static const char *PHASES[] = {"load", "expand", "dfs", "merge", "compact", "output", "resplit"};
enum { PH_LOAD, PH_EXPAND, PH_DFS, PH_MERGE, PH_COMPACT, PH_OUTPUT, PH_RESPLIT };

static DevCnt *dCnt;            // device counters
static DevCnt *hCntPin;         // pinned host copy (watchdog)
static cudaStream_t sMain, sMon;
static double t_start;

struct Bufs {
  u64 capI, capF, capC;
  u32 *it_root[2]; u64 *it_s0[2];
  u64 *key, *tq, *tr; u32 *inodes, *flagA, *flagB, *posA, *posB;
  u32 *f_item[2]; u64 *f_q[2], *f_r[2]; u8 *f_w[2]; u32 *f_cnt, *f_pos;
  u32 *c_item; u64 *c_key, *c_q, *c_r;
  u32 *v_root; u64 *v_s0, *v_q, *v_r;   // verbose compaction
  void *scan_tmp; size_t scan_tmp_bytes;
  u32 *rcert; u8 *rlast; unsigned long long *rtotal; u64 maxR;
};
static Bufs D;
static AmTables T;
static int g_verbose = 0;
static u64 g_fill = 0;
static long long g_unit_nodes = 131072;
static int g_force_split = -1;
static int g_unit_blocks = 0;    // persistent grid size

// statistics
static double Zsum_nodes[41], Zsum_items[41];
static unsigned long long st_items[41], st_cert[41], st_nodes[41];
static unsigned int st_max_item_nodes = 0;

static void *watchdog(void *) {
  double log_sec = env_d("AMANO_LOG_SEC", 30), stall_sec = env_d("AMANO_STALL_SEC", 900);
  double last_log = now_sec(), last_change = now_sec();
  unsigned long long last_nodes = 0, last_units = 0, prev_nodes_log = 0;
  double prev_t_log = now_sec();
  bool stall_warned = false;
  while (!G.stop.load()) {
    usleep(200000);
    double t = now_sec();
    if (t - last_log < log_sec && !(t - last_change > stall_sec && !stall_warned)) continue;
    // read device counters on the monitor stream (concurrent with running kernels)
    if (cudaMemcpyAsync(hCntPin, dCnt, sizeof(DevCnt), cudaMemcpyDeviceToHost, sMon) != cudaSuccess) continue;
    if (cudaStreamSynchronize(sMon) != cudaSuccess) continue;
    unsigned long long nodes = hCntPin->nodes, units = hCntPin->units_done;
    if (nodes != last_nodes || units != last_units) { last_change = t; last_nodes = nodes; last_units = units; stall_warned = false; }
    int ph = G.phase.load();
    if (ph == PH_DFS && t - last_change > stall_sec && !stall_warned) {
      fprintf(stderr, "STALL no progress for %.0f s: batch=%lld level=%d units=%llu/%lld nodes=%llu\n",
              t - last_change, G.batch.load(), G.level.load(), units - G.units_base.load(), G.units_total.load(), nodes);
      stall_warned = true;
    }
    if (t - last_log >= log_sec) {
      double rate = (t > prev_t_log) ? (double)(nodes - prev_nodes_log) / (t - prev_t_log) : 0;
      fprintf(stderr, "P t=%.0f batch=%lld/%lld roots=[%lld,%lld) roots_done=%lld level=%d phase=%s d=%d items=%lld units=%llu/%lld nodes=%llu rate=%.3e\n",
              t - t_start, G.batch.load(), G.nbatch.load(), G.ra.load(), G.rb.load(), G.roots_done.load(), G.level.load(),
              PHASES[ph], G.d.load(), G.n_items.load(), units - G.units_base.load(), G.units_total.load(), nodes, rate);
      last_log = t; prev_nodes_log = nodes; prev_t_log = t;
    }
  }
  return NULL;
}

static inline unsigned grid_for(u64 n) { return (unsigned)((n + BS - 1) / BS); }

static void scan_u32(const u32 *in, u32 *out, u64 n) {
  size_t bytes = D.scan_tmp_bytes;
  CK(cub::DeviceScan::ExclusiveSum(D.scan_tmp, bytes, in, out, (int)n, sMain));
}
static u32 d_get_u32(const u32 *p) { u32 v; CK(cudaMemcpyAsync(&v, p, 4, cudaMemcpyDeviceToHost, sMain)); CK(cudaStreamSynchronize(sMain)); return v; }
static void get_cnt(DevCnt &c) { CK(cudaMemcpyAsync(&c, dCnt, sizeof c, cudaMemcpyDeviceToHost, sMain)); CK(cudaStreamSynchronize(sMain)); }
static void set_cnt_field(size_t off, u64 v, size_t sz) {
  CK(cudaMemcpyAsync((char *)dCnt + off, &v, sz, cudaMemcpyHostToDevice, sMain)); CK(cudaStreamSynchronize(sMain));
}
static void check_guards(const char *where, long long root, int l) {
  DevCnt c; get_cnt(c);
  if (c.guard_q) { fprintf(stderr, "GUARD q>=2^40 (%s) batch-root %lld level %d\n", where, root, l); fflush(stdout); exit(2); }
}

// ------------------------------------------------------------------ solve one level
// Items it_s0[0..n) (device), all of level l0. Result per item: D.key (INF = open), D.tq/D.tr
// (terminal), D.inodes (visit counts). Returns visited nodes.
static unsigned long long solve_level(int l0, const u64 *it_s0, u64 n) {
  const int l2 = 2 * l0;
  DevCnt c0; get_cnt(c0);
  unsigned long long nodes0 = c0.nodes;
  kFillKey<<<grid_for(n), BS, 0, sMain>>>(n, D.key, D.inodes); CKL();
  // ---- choose the split depth
  int dmax = l2 - 17;
  double zest = (Zsum_items[l0] > 0) ? Zsum_nodes[l0] / Zsum_items[l0] : 168.0 * pow(1.575, l0 - 15);
  bool want_split;
  if (g_force_split >= 0) want_split = std::min(g_force_split, dmax) > 0;
  else want_split = !(zest <= (double)g_unit_nodes && n >= g_fill);
  if (want_split && n > D.capF) want_split = false;
  int d = 0, cur = 0;
  u64 nf = n, ncand = 0;
  unsigned long long exp_nodes = 0;
  set_cnt_field(offsetof(DevCnt, n_cand), 0, 8);
  if (want_split) {
    G.phase = PH_EXPAND;
    kInitFrontier<<<grid_for(n), BS, 0, sMain>>>(n, it_s0, D.f_item[0], D.f_q[0], D.f_r[0], D.f_w[0]); CKL();
    for (;;) {
      bool more;
      if (g_force_split >= 0) more = d < std::min(g_force_split, dmax);
      else more = d < dmax && (nf < g_fill || (double)n * zest / (double)nf > (double)g_unit_nodes);
      if (!more || nf == 0) break;
      set_cnt_field(offsetof(DevCnt, n_acc), 0, 8);
      kExpCount<<<grid_for(nf), BS, 0, sMain>>>(nf, l0, d, D.f_item[cur], D.f_q[cur], D.f_r[cur], D.f_w[cur], D.key, D.f_cnt, T, dCnt); CKL();
      u32 zero = 0; CK(cudaMemcpyAsync(D.f_cnt + nf, &zero, 4, cudaMemcpyHostToDevice, sMain));
      scan_u32(D.f_cnt, D.f_pos, nf + 1);
      u64 nnext = d_get_u32(D.f_pos + nf);
      DevCnt cc; get_cnt(cc);
      if (nnext > D.capF || ncand + cc.n_acc > D.capC) break;   // next pass does not fit: stop here
      kExpWrite<<<grid_for(nf), BS, 0, sMain>>>(nf, l0, d, D.f_item[cur], D.f_q[cur], D.f_r[cur], D.f_w[cur], D.f_cnt, D.f_pos,
          D.f_item[cur ^ 1], D.f_q[cur ^ 1], D.f_r[cur ^ 1], D.f_w[cur ^ 1], D.key, D.inodes, D.c_item, D.c_key, D.c_q, D.c_r, T, dCnt); CKL();
      exp_nodes += nf;
      ncand += cc.n_acc;
      cur ^= 1; nf = nnext; d++;
    }
  }
  G.d = d;
  // ---- DFS
  G.phase = PH_DFS;
  u64 nunits = (d == 0) ? n : nf;
  G.units_total = (long long)nunits;
  {
    DevCnt cc; get_cnt(cc);
    G.units_base = (long long)cc.units_done;
  }
  set_cnt_field(offsetof(DevCnt, next_unit), 0, 8);
  if (nunits > 0) {
    if (d == 0) {
      kUnits<true><<<g_unit_blocks, BS, 0, sMain>>>(l0, 0, n, it_s0, NULL, NULL, NULL, NULL, NULL,
          D.key, D.tq, D.tr, NULL, D.inodes, T, dCnt); CKL();
    } else {
      // unit outputs go to the other frontier buffer
      int o = cur ^ 1;
      kUnits<false><<<g_unit_blocks, BS, 0, sMain>>>(l0, d, nunits, NULL, D.f_item[cur], D.f_q[cur], D.f_r[cur], D.f_w[cur], D.key,
          NULL, D.f_q[o], D.f_r[o], D.f_w[o], D.inodes, T, dCnt); CKL();
      // keep phase=dfs (watched for stalls) until the unit kernel has finished
      CK(cudaStreamSynchronize(sMain));
      G.phase = PH_MERGE;
      kMergeUnitsMin<<<grid_for(nunits), BS, 0, sMain>>>(nunits, D.f_item[cur], D.f_w[o], D.key); CKL();
      kMergeUnitsTerm<<<grid_for(nunits), BS, 0, sMain>>>(nunits, D.f_item[cur], D.f_w[o], D.f_q[o], D.f_r[o], D.key, D.tq, D.tr); CKL();
    }
  }
  if (ncand > 0) {
    G.phase = PH_MERGE;
    kMergeCands<<<grid_for(ncand), BS, 0, sMain>>>(ncand, D.c_item, D.c_key, D.c_q, D.c_r, D.key, D.tq, D.tr); CKL();
  }
  CK(cudaStreamSynchronize(sMain));
  DevCnt c1; get_cnt(c1);
  if (c1.guard_q) { fprintf(stderr, "GUARD q>=2^40 at level %d\n", l0); fflush(stdout); exit(2); }
  unsigned long long nodes = c1.nodes - nodes0 + exp_nodes;
  // expansion nodes are not in the device counter: add them for the progress total
  if (exp_nodes) set_cnt_field(offsetof(DevCnt, nodes), c1.nodes + exp_nodes, 8);
  Zsum_nodes[l0] += (double)nodes; Zsum_items[l0] += (double)n;
  return nodes;
}

// ------------------------------------------------------------------ output helpers
static char *obuf; static size_t opos = 0; static size_t ocap = 0;
static void out_flush() { if (opos) { fwrite(obuf, 1, opos, stdout); opos = 0; } fflush(stdout); }
static inline void out_room(size_t n) { if (opos + n > ocap) { fwrite(obuf, 1, opos, stdout); opos = 0; } }
static inline void out_ll(long long v) {
  char tmp[24]; int k = 0; unsigned long long x;
  if (v < 0) { obuf[opos++] = '-'; x = (unsigned long long)(-(v + 1)) + 1; } else x = (unsigned long long)v;
  do { tmp[k++] = (char)('0' + x % 10); x /= 10; } while (x);
  while (k) obuf[opos++] = tmp[--k];
}
static inline void out_c(char c) { obuf[opos++] = c; }
static inline void out_s(const char *s) { while (*s) obuf[opos++] = *s++; }

struct VRec { u32 root; u64 s0, q, r; };

// ------------------------------------------------------------------ batch
// Returns 0 on success, 1 if a buffer overflowed (caller halves R and retries).
static int run_batch(const std::vector<u64> &Lin, const std::vector<long long> &roots, size_t b0, size_t R,
                     long long CertAll[NLEV], double vhost_bytes) {
  G.ra = roots[b0]; G.rb = roots[b0 + R - 1] + 1;
  double tb = now_sec();
  CK(cudaMemsetAsync(D.rcert, 0, sizeof(u32) * R * NLEV, sMain));
  CK(cudaMemsetAsync(D.rlast, 0, R, sMain));
  CK(cudaMemsetAsync(D.rtotal, 0, sizeof(unsigned long long) * R, sMain));
  {
    std::vector<u32> hr(R); std::vector<u64> hs(R);
    for (size_t i = 0; i < R; i++) { hr[i] = (u32)i; hs[i] = Lin[roots[b0 + i]]; }
    CK(cudaMemcpyAsync(D.it_root[0], hr.data(), 4 * R, cudaMemcpyHostToDevice, sMain));
    CK(cudaMemcpyAsync(D.it_s0[0], hs.data(), 8 * R, cudaMemcpyHostToDevice, sMain));
    CK(cudaStreamSynchronize(sMain));
  }
  std::vector<std::vector<VRec>> vrec(41);
  double vbytes = 0;
  u64 n = R; int cur = 0, l = LSTART;
  unsigned long long bnodes = 0, lv_items[41] = {0}, lv_cert[41] = {0}, lv_nodes[41] = {0};
  unsigned int bmax = 0;
  int Lmax = LSTART;
  for (;; l++) {
    if (n == 0) break;
    Lmax = l;
    G.level = l; G.n_items = (long long)n;
    set_cnt_field(offsetof(DevCnt, max_item_nodes), 0, 4);
    unsigned long long nodes = solve_level(l, D.it_s0[cur], n);
    bnodes += nodes; lv_nodes[l] += nodes; lv_items[l] += n;
    G.phase = PH_COMPACT;
    kCount<<<grid_for(n), BS, 0, sMain>>>(n, l, D.it_root[cur], D.key, D.inodes, D.flagA, D.flagB, D.rcert, D.rlast, D.rtotal, dCnt); CKL();
    u32 zero = 0;
    CK(cudaMemcpyAsync(D.flagA + n, &zero, 4, cudaMemcpyHostToDevice, sMain));
    CK(cudaMemcpyAsync(D.flagB + n, &zero, 4, cudaMemcpyHostToDevice, sMain));
    scan_u32(D.flagA, D.posA, n + 1);
    scan_u32(D.flagB, D.posB, n + 1);
    u64 nopen = d_get_u32(D.posA + n), ncert = d_get_u32(D.posB + n);
    lv_cert[l] += ncert;
    DevCnt cc; get_cnt(cc);
    if (cc.max_item_nodes > bmax) bmax = cc.max_item_nodes;
    if (cc.guard_total) { fprintf(stderr, "GUARD per-root total queued items >= %llu in batch roots [%lld,%lld) level %d\n", CMAX_GUARD, G.ra.load(), G.rb.load(), l); fflush(stdout); exit(2); }
    if (g_verbose && ncert) {
      kCompactCert<<<grid_for(n), BS, 0, sMain>>>(n, D.flagB, D.posB, D.it_root[cur], D.it_s0[cur], D.tq, D.tr, D.v_root, D.v_s0, D.v_q, D.v_r); CKL();
      std::vector<u32> hr(ncert); std::vector<u64> hs(ncert), hq(ncert), hrr(ncert);
      CK(cudaMemcpyAsync(hr.data(), D.v_root, 4 * ncert, cudaMemcpyDeviceToHost, sMain));
      CK(cudaMemcpyAsync(hs.data(), D.v_s0, 8 * ncert, cudaMemcpyDeviceToHost, sMain));
      CK(cudaMemcpyAsync(hq.data(), D.v_q, 8 * ncert, cudaMemcpyDeviceToHost, sMain));
      CK(cudaMemcpyAsync(hrr.data(), D.v_r, 8 * ncert, cudaMemcpyDeviceToHost, sMain));
      CK(cudaStreamSynchronize(sMain));
      vbytes += (double)ncert * sizeof(VRec);
      if (vbytes > vhost_bytes) {
        if (R == 1) { fprintf(stderr, "FATAL verbose host memory exceeded for root %lld at level %d\n", roots[b0], l); fflush(stdout); exit(2); }
        fprintf(stderr, "RESPLIT verbose host memory (%.0f B) exceeded at level %d, R=%zu\n", vbytes, l, R);
        return 1;
      }
      std::vector<VRec> &V = vrec[l];
      V.resize(ncert);
      for (u64 i = 0; i < ncert; i++) V[i] = VRec{hr[i], hs[i], hq[i], hrr[i]};
    }
    if (nopen == 0) { n = 0; continue; }
    if (l >= LMAXSUP) {
      // find a root with an open item for the message
      std::vector<u32> hf(n), hr(n);
      CK(cudaMemcpy(hf.data(), D.flagA, 4 * n, cudaMemcpyDeviceToHost));
      CK(cudaMemcpy(hr.data(), D.it_root[cur], 4 * n, cudaMemcpyDeviceToHost));
      long long p = -1; for (u64 i = 0; i < n; i++) if (hf[i]) { p = roots[b0 + hr[i]]; break; }
      fprintf(stderr, "GUARD level>=38 root %lld\n", p); fflush(stdout); exit(2);
    }
    if (3 * nopen > D.capI) {
      if (R == 1) { fprintf(stderr, "FATAL item buffer overflow (%llu items) for root %lld at level %d\n", 3 * (unsigned long long)nopen, roots[b0], l + 1); fflush(stdout); exit(2); }
      fprintf(stderr, "RESPLIT item buffer overflow (%llu > %llu) at level %d, R=%zu\n", 3 * (unsigned long long)nopen, (unsigned long long)D.capI, l + 1, R);
      return 1;
    }
    u64 p3 = 1; for (int e = 0; e < l + 1; e++) p3 *= 3;
    kExpand3<<<grid_for(n), BS, 0, sMain>>>(n, p3, D.flagA, D.posA, D.it_root[cur], D.it_s0[cur], D.it_root[cur ^ 1], D.it_s0[cur ^ 1]);
    CKL();
    (void)0;
    cur ^= 1; n = 3 * nopen;
  }
  (void)Lmax;
  // ---- per-root output
  G.phase = PH_OUTPUT;
  std::vector<u32> hc(R * NLEV); std::vector<u8> hl(R);
  CK(cudaMemcpyAsync(hc.data(), D.rcert, 4 * R * NLEV, cudaMemcpyDeviceToHost, sMain));
  CK(cudaMemcpyAsync(hl.data(), D.rlast, R, cudaMemcpyDeviceToHost, sMain));
  CK(cudaStreamSynchronize(sMain));
  std::vector<u64> off(41, 0);
  for (size_t i = 0; i < R; i++) {
    long long p = roots[b0 + i];
    u32 numT = 0;
    for (int lv = 0; lv < NLEV; lv++) {
      u32 c = hc[i * NLEV + lv];
      if (g_verbose && c) {
        int L = LSTART + lv;
        const std::vector<VRec> &V = vrec[L];
        for (u32 j = 0; j < c; j++) {
          const VRec &v = V[off[L] + j];
          if (v.root != (u32)i) { fprintf(stderr, "internal error: verbose record order\n"); exit(2); }
          unsigned __int128 tval = (unsigned __int128)v.q * AM_B + v.r;
          long long h = (long long)(tval >> 60), lo = (long long)(tval & ((((unsigned __int128)1) << 60) - 1));
          out_room(160);
          out_ll(++numT); out_c(' '); out_ll(L); out_c(' '); out_ll((long long)v.s0); out_c(' ');
          out_ll(h); out_c(' '); out_ll(lo); out_c(' '); out_ll(2 * L); out_c('\n');
        }
        off[L] += c;
      } else numT += c;
    }
    out_room(400);
    out_s("F "); out_ll((int)numT); out_s(" L"); out_ll(hl[i]); out_s(" [");
    for (int lv = 0; lv < NLEV; lv++) { out_ll((int)hc[i * NLEV + lv]); out_c(' '); CertAll[lv] += hc[i * NLEV + lv]; }
    out_s("] "); out_ll(p + 1); out_c('\n');
  }
  out_flush();
  for (int lv = 15; lv <= 40; lv++) { st_items[lv] += lv_items[lv]; st_cert[lv] += lv_cert[lv]; st_nodes[lv] += lv_nodes[lv]; }
  if (bmax > st_max_item_nodes) st_max_item_nodes = bmax;
  double dt = now_sec() - tb;
  int maxL = 0; for (size_t i = 0; i < R; i++) maxL = std::max(maxL, (int)hl[i]);
  fprintf(stderr, "B %lld-%lld sec=%.3f nodes=%llu maxlevel=%d roots/s=%.3f nodes/s=%.4e\n", roots[b0] + 1, roots[b0 + R - 1] + 1,
          dt, bnodes, maxL, R / dt, bnodes / dt);
  return 0;
}

// ------------------------------------------------------------------ items test mode
static int items_mode(const char *fn) {
  FILE *fp = fopen(fn, "r");
  if (!fp) { fprintf(stderr, "cannot open %s\n", fn); return 1; }
  std::vector<u64> s; std::vector<int> l;
  unsigned long long a; int b;
  while (fscanf(fp, "%llu %d", &a, &b) == 2) {
    if (b < 15 || b > LMAXSUP) { fprintf(stderr, "item level %d unsupported\n", b); return 1; }
    s.push_back(a); l.push_back(b);
  }
  fclose(fp);
  size_t n = s.size();
  std::vector<int> cert(n); std::vector<u64> tq(n), tr(n);
  for (int lv = 15; lv <= LMAXSUP; lv++) {
    std::vector<size_t> idx;
    for (size_t i = 0; i < n; i++) if (l[i] == lv) idx.push_back(i);
    for (size_t c0 = 0; c0 < idx.size(); c0 += D.capI) {
      size_t m = std::min((size_t)D.capI, idx.size() - c0);
      std::vector<u64> hs(m);
      for (size_t j = 0; j < m; j++) hs[j] = s[idx[c0 + j]];
      CK(cudaMemcpy(D.it_s0[0], hs.data(), 8 * m, cudaMemcpyHostToDevice));
      double t0 = now_sec();
      unsigned long long nodes = solve_level(lv, D.it_s0[0], m);
      double dt = now_sec() - t0;
      fprintf(stderr, "level %d items %zu d=%d nodes %llu time %.3f s -> %.3e nodes/s\n", lv, m, G.d.load(), nodes, dt, nodes / dt);
      std::vector<u64> hk(m), hq(m), hr(m);
      CK(cudaMemcpy(hk.data(), D.key, 8 * m, cudaMemcpyDeviceToHost));
      CK(cudaMemcpy(hq.data(), D.tq, 8 * m, cudaMemcpyDeviceToHost));
      CK(cudaMemcpy(hr.data(), D.tr, 8 * m, cudaMemcpyDeviceToHost));
      for (size_t j = 0; j < m; j++) { size_t i = idx[c0 + j]; cert[i] = hk[j] != KEY_INF; tq[i] = hq[j]; tr[i] = hr[j]; }
    }
  }
  for (size_t i = 0; i < n; i++) {
    unsigned __int128 v = (unsigned __int128)tq[i] * AM_B + tr[i];
    printf("%llu %d %d %lld %lld\n", (unsigned long long)s[i], l[i], cert[i], cert[i] ? (long long)(v >> 60) : 0LL,
           cert[i] ? (long long)(v & ((((unsigned __int128)1) << 60) - 1)) : 0LL);
  }
  return 0;
}

// ------------------------------------------------------------------ allocation
template <typename X> static void dalloc(X *&p, u64 n) { CK(cudaMalloc((void **)&p, sizeof(X) * std::max<u64>(n, 1))); }

static void alloc_all(double mem_gb, u64 maxR) {
  double budget = mem_gb * 1e9 - 64e6;   // tables ~48 MB + slack
  // bytes per item: 2x(4+8) items, key/tq/tr 24, inodes 4, flags 2x4, pos 2x4, verbose 28
  double perI = 24 + 24 + 4 + 8 + 8 + (g_verbose ? 28 : 0);
  // bytes per frontier slot: 2x(4+8+8+1), cnt 4, pos 4, candidates 28
  double perF = 42 + 8 + 28;
  budget -= (double)maxR * (NLEV * 4 + 1 + 8);
  u64 capI = (u64)(budget * 0.55 / perI), capF = (u64)(budget * 0.45 / perF);
  capI = std::min<u64>(capI, 2000000000ULL); capF = std::min<u64>(capF, 2000000000ULL);
  D.capI = capI; D.capF = capF; D.capC = capF; D.maxR = maxR;
  for (int b = 0; b < 2; b++) { dalloc(D.it_root[b], capI); dalloc(D.it_s0[b], capI); }
  dalloc(D.key, capI); dalloc(D.tq, capI); dalloc(D.tr, capI); dalloc(D.inodes, capI);
  dalloc(D.flagA, capI + 1); dalloc(D.flagB, capI + 1); dalloc(D.posA, capI + 1); dalloc(D.posB, capI + 1);
  for (int b = 0; b < 2; b++) { dalloc(D.f_item[b], capF); dalloc(D.f_q[b], capF); dalloc(D.f_r[b], capF); dalloc(D.f_w[b], capF); }
  dalloc(D.f_cnt, capF + 1); dalloc(D.f_pos, capF + 1);
  dalloc(D.c_item, capF); dalloc(D.c_key, capF); dalloc(D.c_q, capF); dalloc(D.c_r, capF);
  if (g_verbose) { dalloc(D.v_root, capI); dalloc(D.v_s0, capI); dalloc(D.v_q, capI); dalloc(D.v_r, capI); }
  else { D.v_root = NULL; D.v_s0 = D.v_q = D.v_r = NULL; }
  dalloc(D.rcert, maxR * NLEV); dalloc(D.rlast, maxR); dalloc(D.rtotal, maxR);
  u64 nscan = std::max(capI, capF) + 1;
  D.scan_tmp = NULL; D.scan_tmp_bytes = 0;
  CK(cub::DeviceScan::ExclusiveSum(D.scan_tmp, D.scan_tmp_bytes, D.flagA, D.posA, (int)nscan));
  CK(cudaMalloc(&D.scan_tmp, D.scan_tmp_bytes));
  fprintf(stderr, "alloc: capI=%llu capF=%llu maxR=%llu scan_tmp=%zu B\n", (unsigned long long)capI, (unsigned long long)capF,
          (unsigned long long)maxR, D.scan_tmp_bytes);
}

// ------------------------------------------------------------------ main
int main(int argc, char **argv) {
  if (argc < 3 || argc > 4) { printf("foo start width [v]\n"); exit(0); }
  g_verbose = (argc == 4);
  t_start = now_sec();
  bool selftest = env_ll("AMANO_SELFTEST", 0) == 1;
  const char *items_file = getenv("AMANO_ITEMS");
  const char *index_file = getenv("AMANO_INDEX_FILE");
  std::string dir = getenv("AMANO_DATA_DIR") ? getenv("AMANO_DATA_DIR") : ".";
  int dev = (int)env_ll("AMANO_DEVICE", 0);
  double mem_gb = std::min(env_d("AMANO_MEM_GB", 9), 10.0);
  long long R0 = env_ll("AMANO_BATCH", g_verbose ? 2048 : 16384);
  g_unit_nodes = env_ll("AMANO_UNIT_NODES", 131072);
  g_force_split = (int)env_ll("AMANO_FORCE_SPLIT", -1);
  double vhost = env_d("AMANO_VHOST_GB", 8) * 1e9;
  if (R0 < 1) R0 = 1;

  CK(cudaSetDevice(dev));
  CK(cudaStreamCreateWithFlags(&sMain, cudaStreamNonBlocking));
  CK(cudaStreamCreateWithFlags(&sMon, cudaStreamNonBlocking));
  {
    u64 p3[41]; p3[0] = 1; for (int i = 1; i < 41; i++) p3[i] = p3[i - 1] * 3;
    CK(cudaMemcpyToSymbol(cP3, p3, sizeof p3));
  }
  if (selftest) {
    // constants
    int bad = 0;
    u64 b = 1; for (int i = 0; i < 39; i++) b *= 3;
    if (b != AM_B || b / 3 != AM_B38) bad++;
    if (AM_INV3 * 3ULL != 1ULL) bad++;
    if ((1ULL << 32) % 27 != 22) bad++;
    const u64 N = 10000000ULL;
    unsigned long long hf = 0;
    for (u64 i = 0; i < N; i++) hf += selftest_one(i);
    unsigned long long *dfails, gf = 0;
    CK(cudaMalloc(&dfails, 8)); CK(cudaMemset(dfails, 0, 8));
    kSelftest<<<grid_for(N), BS>>>(N, dfails); CKL();
    CK(cudaMemcpy(&gf, dfails, 8, cudaMemcpyDeviceToHost));
    fprintf(stderr, "selftest: constants bad=%d host fails=%llu gpu fails=%llu (N=%llu)\n", bad, hf, gf, (unsigned long long)N);
    if (bad || hf || gf) { fprintf(stderr, "SELFTEST FAILED\n"); return 2; }
    fprintf(stderr, "SELFTEST OK\n"); printf("SELFTEST OK\n");
    return 0;
  }

  // ---- roots to process
  std::vector<long long> roots;
  long long Lposstart = atoi(argv[1]), Lposend = 0;
  long long hdr_from, hdr_to;
  if (!items_file) {
    if (index_file) {
      FILE *fp = fopen(index_file, "r");
      if (!fp) { fprintf(stderr, "cannot open index file %s\n", index_file); return 1; }
      long long x;
      while (fscanf(fp, "%lld", &x) == 1) {
        if (x < 0 || x >= L15N) { fprintf(stderr, "index %lld out of range\n", x); return 1; }
        roots.push_back(x);
      }
      fclose(fp);
      if (roots.empty()) { fprintf(stderr, "empty index file\n"); return 1; }
      hdr_from = roots.front() + 1; hdr_to = roots.back() + 1;
    } else {
      Lposend = Lposstart + atoi(argv[2]);
      if (Lposend > L15N) Lposend = L15N;
      if (Lposstart < 0 || Lposstart >= L15N) { fprintf(stderr, "start %lld out of range [0,%d)\n", Lposstart, L15N); return 1; }
      for (long long p = Lposstart; p < std::max(Lposend, Lposstart + 1); p++) roots.push_back(p);
      hdr_from = Lposstart + 1; hdr_to = Lposend;
    }
  }

  // ---- tables
  G.phase = PH_LOAD;
  double tl = now_sec();
  u8 *h16 = load_table(dir, 16, 28697814ULL), *h14 = load_table(dir, 14, 3188646ULL);
  u8 *h10 = load_table(dir, 10, 39366ULL), *h6 = load_table(dir, 6, 486ULL);
  std::vector<u64> Lin;
  if (!items_file) Lin = load_l15(dir);
  {
    u8 *d16, *d14, *d10, *d6;
    CK(cudaMalloc(&d16, AM_P16)); CK(cudaMalloc(&d14, AM_P14)); CK(cudaMalloc(&d10, AM_P10)); CK(cudaMalloc(&d6, AM_P6));
    CK(cudaMemcpy(d16, h16, AM_P16, cudaMemcpyHostToDevice)); CK(cudaMemcpy(d14, h14, AM_P14, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(d10, h10, AM_P10, cudaMemcpyHostToDevice)); CK(cudaMemcpy(d6, h6, AM_P6, cudaMemcpyHostToDevice));
    T.E16 = d16; T.E14 = d14; T.E10 = d10; T.E6 = d6;
    free(h16); free(h14); free(h10); free(h6);
  }
  fprintf(stderr, "tables loaded in %.2f s\n", now_sec() - tl);

  // ---- device setup
  CK(cudaMalloc(&dCnt, sizeof(DevCnt))); CK(cudaMemset(dCnt, 0, sizeof(DevCnt)));
  CK(cudaMallocHost(&hCntPin, sizeof(DevCnt)));
  {
    cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, dev));
    int nb = 0; CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&nb, kUnits<false>, BS, 0));
    int nb2 = 0; CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&nb2, kUnits<true>, BS, 0));
    nb = std::min(nb, nb2);
    g_unit_blocks = nb * prop.multiProcessorCount;
    g_fill = (u64)env_ll("AMANO_FILL", 4LL * g_unit_blocks * BS);
    fprintf(stderr, "device %d %s SMs=%d blocks/SM=%d persistent blocks=%d FILL=%llu\n", dev, prop.name, prop.multiProcessorCount, nb,
            g_unit_blocks, (unsigned long long)g_fill);
  }
  alloc_all(mem_gb, items_file ? 1 : (u64)std::min<long long>(R0, (long long)roots.size()));
  pthread_t wd; pthread_create(&wd, NULL, watchdog, NULL);

  if (items_file) {
    int rc = items_mode(items_file);
    G.stop = true; pthread_join(wd, NULL);
    return rc;
  }

  ocap = 64 << 20; obuf = (char *)malloc(ocap + 1024);
  static char stdio_buf[1 << 20]; setvbuf(stdout, stdio_buf, _IOFBF, sizeof stdio_buf);
  time_t ti_s = time(NULL);
  printf("C From %lld to %lld : start %s", hdr_from, hdr_to, ctime(&ti_s));
  fflush(stdout);
  long long CertAll[NLEV] = {0};
  size_t Rmax = (size_t)std::min<long long>(R0, (long long)roots.size());
  size_t R = Rmax;
  // after a resplit, do not grow R past half the failing size until 2*Rmax roots further on
  size_t Rcap = Rmax; size_t cap_until = 0;
  G.nbatch = (long long)((roots.size() + Rmax - 1) / Rmax);
  long long bi = 0;
  for (size_t b0 = 0; b0 < roots.size();) {
    size_t r = std::min(R, roots.size() - b0);
    G.batch = bi;
    int rc = run_batch(Lin, roots, b0, r, CertAll, vhost);
    if (rc) {
      G.phase = PH_RESPLIT;
      R = std::max<size_t>(1, r / 2);
      Rcap = R; cap_until = b0 + 2 * Rmax;
      fprintf(stderr, "RESPLIT batch at root %lld: R -> %zu\n", roots[b0], R);
      continue;
    }
    b0 += r; bi++;
    G.roots_done = (long long)b0;
    if (b0 >= cap_until) Rcap = Rmax;
    R = std::min(Rcap, 2 * R);
    G.nbatch = bi + (long long)((roots.size() - b0 + R - 1) / R);
  }
  time_t ti_t = time(NULL);
  printf("C Elapsed time %d (sec) : end %s", (int)(ti_t - ti_s), ctime(&ti_t));
  printf("C [");
  long long sum = 0;
  for (int lv = 0; lv < NLEV; lv++) { printf("%lld ", CertAll[lv]); sum += CertAll[lv]; }
  printf("] %lld\n", sum);
  fflush(stdout);
  G.stop = true; pthread_join(wd, NULL);
  // ---- final statistics
  unsigned long long tn = 0;
  fprintf(stderr, "S level items certified nodes\n");
  for (int lv = 15; lv <= 40; lv++) if (st_items[lv]) {
    fprintf(stderr, "S %d %llu %llu %llu\n", lv, st_items[lv], st_cert[lv], st_nodes[lv]); tn += st_nodes[lv];
  }
  double el = now_sec() - t_start;
  fprintf(stderr, "S total nodes %llu wall %.2f s nodes/s %.4e roots %zu max_item_visits %u\n", tn, el, tn / el, roots.size(), st_max_item_nodes);
  if (st_max_item_nodes >= 40000000u) fprintf(stderr, "WARNING max per-item visits %u >= 4e7 (make_cert ZMax is 5e7)\n", st_max_item_nodes);
  return 0;
}
