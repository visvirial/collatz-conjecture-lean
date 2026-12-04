// al_gpu_host.c: host side of al_gpu (TREE mode of al_vec with the stage 1 on the GPU); see the
// comment at the top of scripts/al_gpu.cu for the build, the usage and the method.
//
// al_vec.c is included verbatim: top(), tree(), frontier(), cover(), cover2() and emitLeaf() are
// al_vec's own code. Per task (class at level `split`) the host computes the root frontier with
// al_vec's frontier(), the GPU (or the CPU reference refTask() below, GPU=0) searches the whole
// task subtree once and returns per-class summaries (T_v and stage-1 work of tree(X) for every
// class X), and treeG() replays tree() on them: same S / L decisions, same hints, same stage-2
// runs (al_vec's cover2), same counters. A task with a failure is rerun by al_vec's tree(); a
// task the GPU cannot fit (after the retries in finishGPU), or every task after a CUDA error, gets
// its stage 1 from refTask on the CPU instead.
// Batches: the summaries of a launch are gathered per task on the GPU and copied once into a
// pinned batch store (no host-side scatter); the next batch runs on the GPU during stage 2.
#define main al_vec_main
#include "al_vec.c"
#undef main
#include "al_gpu.h"
#include <stdint.h>
#include <pthread.h>
#include <unistd.h>

// ---------- progress log (stderr only; stdout is unchanged) ----------
// HEARTBEAT=s (default 300, 0: off): every s seconds one line with the current phase and the
// counters, so that a long CPU fallback or retry loop can be told apart from a hang.
static volatile const char *gPhase = "start";
static volatile u64 hbTasksDone, hbCpuRefStarted, hbCpuRefDone, hbBatches;
static double hbT0;
static void *heartbeat(void *arg) {
  int s = *(int *)arg;
  for (;;) {
    sleep(s);
    fprintf(stderr, "al_gpu: [hb %.0fs] phase=%s batches=%llu tasks_done=%llu cpuref=%llu/%llu\n",
            omp_get_wtime() - hbT0, (const char *)gPhase, (unsigned long long)hbBatches,
            (unsigned long long)hbTasksDone, (unsigned long long)hbCpuRefDone,
            (unsigned long long)hbCpuRefStarted);
  }
  return NULL;
}

static int dmaxv[64], dm1v[64]; // dm1v: the threshold of a type-1 chain step (see buildPrune)
static u64 M3g, P2Mg[DMAXG + 8]; // 3^K3 and 2^k mod 3^K3 (see al_gpu.h)
static int useGPU = 1, checkN = 0, s2cap = 0;
static FILE *dumpf;

// ---------- the record semantics (CPU reference, mirrored by kTasks in al_gpu.cu) ----------
// masks are u128 here (bit k - 1 for each odd move's k <= D <= DMAXG = 128); the GPU splits them into two u64
static inline int ctz128(u128 m) { u64 lo = (u64)m; return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(m >> 64)); }
static inline int topK128(u128 m) {
  u64 hi = (u64)(m >> 64), lo = (u64)m;
  return hi ? 128 - __builtin_clzll(hi) : lo ? 64 - __builtin_clzll(lo) : 0;
}
static inline int pmOfMask(u128 mk) {
  int pm = 0, v = 0;
  while (mk) { int pos = ctz128(mk); mk &= mk - 1; v++; int dl = P * (pos + 1) - Q * v; if (dl > pm) pm = dl; }
  return pm;
}
// dm: the threshold of a chain step at a node 8 mod 9 (type 2), dm1 (<= dm): at a node 2 mod 9
// (type 1, Amano lookahead, al_vec's pruneKeep1); g == 2 iff the current node is 2 mod 9
static inline int chainCount(unsigned x9, int k, int w, int j, int dm, int dm1, int *i0o, int *go) {
  int pm3 = (k & 1) ? 2 : 1;
  int u = (x9 + 3 * ((j * pm3) % 3)) % 9;
  if (u % 3 == 0) return 0;
  int i0 = I0[u];
  int d0 = P * k - Q * w + i0 * P;
  if (d0 + P <= Q) return -1;
  int y9 = (u << i0) % 9, g = y9 == 2 ? 2 : 4;
  *i0o = i0; *go = g;
  int dd = d0 + P - Q, c = 0;
  while (dd <= (g == 2 ? dm1 : dm)) { c++; dd += g * P; g = 6 - g; }
  return c;
}

typedef struct { u64 *x; u128 *m; size_t n, cap; } Buf;
typedef struct { Summ *s; size_t ns, cap; unsigned flags; int task; u64 classes; Buf b[MAXLV][3]; } Ref;

static void refEmit(Ref *R, u64 r, int m, u64 w1rel, int flags, const short *tv) {
  if (R->ns == R->cap) { R->cap = R->cap ? 2 * R->cap : 256; R->s = realloc(R->s, sizeof(Summ) * R->cap); }
  Summ *s = &R->s[R->ns++];
  memset(s, 0, sizeof *s);
  s->r = r; s->w1rel = w1rel; s->task = R->task; s->m = m; s->flags = flags;
  memcpy(s->Tv, tv, sizeof(short) * TVN);
}
static void bufPush(Buf *b, u64 x, u128 m) {
  if (b->n == b->cap) { b->cap = b->cap ? 2 * b->cap : 64; b->x = realloc(b->x, 8 * b->cap); b->m = realloc(b->m, sizeof(u128) * b->cap); }
  b->x[b->n] = x; b->m[b->n++] = m;
}

// the class r mod 3^m (level d = m - split below the task root) with frontier X/M[0..n)
static void refClass(Ref *R, int d, u64 r, const u64 *X, const u128 *M, size_t n, u64 pathWork, u64 *subOut, short *tvOut) {
  int w = split - 1 + d, m = split + d, dm = dmaxv[w + 1], dm1 = dm1v[w + 1];
  u64 wk[3] = {0, 0, 0}, key[3] = {~0ULL, ~0ULL, ~0ULL};
  R->classes++;
  for (int j = 0; j < 3; j++) R->b[d][j].n = 0;
  for (size_t ii = n; ii-- > 0;) {
    u64 x = X[ii]; u128 mk = M[ii];
    unsigned x9 = x % 9; int k = topK128(mk), pm = -1;
    for (int j = 0; j < 3; j++) {
      int i0 = 0, g = 0, c = chainCount(x9, k, w, j, dm, dm1, &i0, &g);
      if (c < 0) {
        wk[j] += 2;
        if (pm < 0) pm = pmOfMask(mk);
        u64 kk = ((u64)pm << 32) | (u64)(n - 1 - ii);
        if (kk < key[j]) key[j] = kk;
        continue;
      }
      wk[j] += c + 2;
      if (!c || key[j] != ~0ULL) continue; // a closed j needs no children
      u64 y = ((x + (u64)(3 * j) * P2Mg[k]) % M3g << i0) % M3g; int kk = k + i0;
      for (int q = 0; q < c; q++) {
        if (kk > DMAXG - 1) { R->flags |= TF_OVF; return; }
        bufPush(&R->b[d][j], (2 * y - 1) / 3, mk | ((u128)1 << kk));
        y = (y << g) % M3g; kk += g; g = 6 - g;
      }
    }
  }
  short tv[TVN]; memset(tv, 0, sizeof tv);
  u64 sub = wk[0] + wk[1] + wk[2];
  int open[3] = {0, 0, 0};
  for (int j = 0; j < 3; j++) {
    if (key[j] != ~0ULL) {
      size_t best = n - 1 - (size_t)(key[j] & 0xffffffffu);
      u128 mk = M[best]; short ctv[TVN]; memset(ctv, 0, sizeof ctv);
      int v = 0;
      while (mk) { int pos = ctz128(mk); mk &= mk - 1; v++; ctv[v - 1] = P * (pos + 1) - Q * v; }
      for (int q = 0; q < TVN; q++) if (ctv[q] > tv[q]) tv[q] = ctv[q];
      if (m + 1 <= mmax) refEmit(R, r + j * P3[m], m + 1, pathWork + wk[j], SF_CLOSED, ctv);
    } else if (R->b[d][j].n == 0 || w + 1 >= Lmax) { R->flags |= TF_FAIL; return; }
    else open[j] = 1;
  }
  for (int j = 2; j >= 0; j--) {
    if (!open[j]) continue;
    u64 cs; short ctv[TVN];
    refClass(R, d + 1, r + j * P3[m], R->b[d][j].x, R->b[d][j].m, R->b[d][j].n, pathWork + wk[j], &cs, ctv);
    if (R->flags) return;
    sub += cs;
    for (int q = 0; q < TVN; q++) if (ctv[q] > tv[q]) tv[q] = ctv[q];
  }
  if (m <= mmax) refEmit(R, r, m, pathWork + sub, 0, tv);
  *subOut = sub; memcpy(tvOut, tv, sizeof tv);
}

// ---------- tasks ----------
typedef struct {
  int c; u64 r; unsigned n; u64 rootWork;
  u64 *x; u128 *mk;     // root frontier (freed after the upload)
  unsigned flags;
  Summ *s; size_t ns;   // summaries, sorted by (m, r)
  size_t soff; int inStore; // GPU tasks: s = bStore + soff (set when the batch is collected), not malloc'd
  u64 hw, classes;
} Task;

static void die(const char *m) { fprintf(stderr, "al_gpu: %s\n", m); exit(2); }

// root frontier of the task with al_vec's frontier(), converted to {x, mask}
static void prepTask(Task *t) {
  St s = {0}; Ent *f;
  int n = frontier(t->r, split, &f, &s, 1);
  t->rootWork = s.work; t->x = NULL; t->mk = NULL; t->n = 0;
  if (n == -1) die("task closed above split");
  if (n == 0) { t->flags |= TF_FAIL; free(f); return; }
  int w = split - 1;
  t->x = malloc(8 * n); t->mk = malloc(sizeof(u128) * n); t->n = n;
  for (int i = 0; i < n; i++) {
    Ent *e = &f[i];
    if (e->p == 0 || (e->p & (e->p - 1))) { t->flags |= TF_OVF; break; }
    int k = 0; u128 p = e->p; while (p > 1) { p >>= 1; k++; }
    if (k > DMAXG || e->x >= 3 * e->p) { t->flags |= TF_OVF; break; }
    if (e->d != P * k - Q * w) die("entry deficit != P k - Q w");
    u128 mk = 0; int prev = 0, pm = 0;
    for (int v = 1; v <= w; v++) {
      int num = e->dl[v] + Q * v;
      if (num % P) die("dl not of the form P k - Q v");
      int kv = num / P;
      if (kv <= prev || kv > DMAXG) die("dl exponents not increasing");
      mk |= (u128)1 << (kv - 1); prev = kv;
      if (e->dl[v] > pm) pm = e->dl[v];
    }
    if (prev != k || pm != e->pm) die("mask conversion mismatch");
    t->x[i] = (u64)(e->x % M3g); t->mk[i] = mk;
  }
  free(f);
}

static int cmpS(const void *a, const void *b) {
  const Summ *x = a, *y = b;
  if (x->m != y->m) return x->m < y->m ? -1 : 1;
  return x->r < y->r ? -1 : x->r > y->r;
}
static Summ *findS(Task *t, u64 r, int m) {
  size_t lo = 0, hi = t->ns;
  while (lo < hi) {
    size_t mid = (lo + hi) / 2; Summ *s = &t->s[mid];
    if (s->m < m || (s->m == m && s->r < r)) lo = mid + 1; else hi = mid;
  }
  if (lo < t->ns && t->s[lo].m == m && t->s[lo].r == r) return &t->s[lo];
  return NULL;
}

// ---------- stage 2 with a cap (S2CAP=1; only used for the predicate work > W0 of split nodes) ----------
// copies of ext (full = 0), cov2 and cover2 of al_vec.c that stop (return 2) once s->work > W0
static int extc(Ent *f, int n, int j, int w, int T, Ent **g, int *gn, int *cap, St *s) {
  *gn = 0;
  for (int i = n - 1; i >= 0; i--) {
    u128 y = f[i].x + (u128)3 * j * f[i].p, p = f[i].p;
    int i0 = I0[(int)(y % 9)];
    y <<= i0; p <<= i0; int d = f[i].d + i0 * P;
    for (;;) {
      s->work++;
      if (s->work > W0) return 2;
      int y9 = (int)(y % 9);
      if (y9 != 2 && y9 != 8) break;
      if (d + P <= Q) return 1;
      if (!useful(d + P - Q, w + 1, T)) break;
      if (*gn == *cap) { *cap *= 2; *g = realloc(*g, sizeof(Ent) * *cap); }
      Ent *e = &(*g)[(*gn)++];
      e->x = (2 * y - 1) / 3; e->p = 2 * p; e->d = d + P - Q;
      s->ent++;
      int gg = y9 == 2 ? 2 : 4;
      y <<= gg; p <<= gg; d += gg * P;
    }
    s->work++;
    if (s->work > W0) return 2;
  }
  return 0;
}
static int cov2c(Ent *f, int n, int w, int *tb, St *s) {
  if (n == 0 || w >= Lmax) return 0;
  int cap = 64, gn; Ent *g = malloc(sizeof(Ent) * cap);
  int ok = 1;
  for (int j = 0; j < 3 && ok == 1; j++) {
    int e = extc(f, n, j, w, tb[w + 1], &g, &gn, &cap, s);
    if (e == 2) { ok = 2; break; }
    if (e) { s->cw++; continue; }
    Ent *h = malloc(sizeof(Ent) * (gn ? gn : 1)); memcpy(h, g, sizeof(Ent) * gn);
    ok = cov2c(h, gn, w + 1, tb, s);
    free(h);
  }
  free(g);
  return ok;
}
// returns 1 iff the stage-2 work of cover2(r, m, tb) exceeds W0
static int over2(u64 r, int m, int *tb) {
  St st = {0}, *s = &st;
  int n = 1, cap = 64, gn; Ent *g = malloc(sizeof(Ent) * cap);
  Ent *f = malloc(sizeof(Ent) * 64); int fcap = 64;
  memset(f, 0, sizeof(Ent)); f[0].x = r % 3; f[0].p = 1;
  u64 rr = r / 3;
  for (int lev = 1; lev < m; lev++) {
    int j = rr % 3; rr /= 3;
    int e = extc(f, n, j, lev - 1, tb[lev], &g, &gn, &cap, s);
    if (e) { free(g); free(f); return e == 2; }
    if (gn > fcap) { fcap = gn; f = realloc(f, sizeof(Ent) * fcap); }
    memcpy(f, g, sizeof(Ent) * gn); n = gn;
  }
  free(g);
  int ok = cov2c(f, n, m - 1, tb, s);
  free(f);
  return ok == 2;
}

// ---------- tree() replayed on the summaries ----------
static u64 nCheck, nCheckBad, nMissing;
static void checkNode(u64 r, int m, int *tb, u64 w1, int closed) {
  St s = {0}; Ent *f;
  int n = frontier(r, m, &f, &s, 1), ok = 1;
  if (n != -1) ok = cover(f, n, m - 1, &s, 1);
  free(f);
  int bad = s.work != w1 || (n == -1) != closed || !ok;
  for (int v = 0; v < LW; v++) if (s.Tv[v] != tb[v]) bad = 1;
  #pragma omp atomic
  nCheck++;
  if (bad) {
    #pragma omp atomic
    nCheckBad++;
    #pragma omp critical(chk)
    fprintf(stderr, "CHECK MISMATCH r=%llu m=%d work %llu vs %llu closed %d vs %d ok=%d\n", r, m, s.work, w1, n == -1, closed, ok);
  }
}

static void treeG(Task *t, u64 r, int m, Ad *a) {
  Summ *S = findS(t, r, m);
  if (!S) { // cannot happen (every class up to mmax has a summary); al_vec's own tree() is exact
    #pragma omp atomic
    nMissing++;
    tree(r, m, a); return;
  }
  int tb[LW]; memset(tb, 0, sizeof tb);
  for (int v = 1; v <= TVN && v < LW; v++) tb[v] = S->Tv[v - 1];
  u64 w1 = t->rootWork + S->w1rel;
  int closed = S->flags & SF_CLOSED;
  if (checkN) {
    u64 h = r * 64 + m; h ^= h >> 30; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 27; h *= 0x94D049BB133111EBULL; h ^= h >> 31;
    if (h % checkN == 0) checkNode(r, m, tb, w1, closed);
  }
  if (closed) { // tree()'s n == -1 branch
    St s2 = {0}; int ok2 = cover2(r, m, tb, &s2);
    a->w1 += w1; a->w2 += s2.work; a->chunks++; a->fail += !ok2;
    emitLeaf(r, m, tb, ok2, s2.work);
    return;
  }
  a->w1 += w1;
  if (s2cap && m < mmax) {
    if (over2(r, m, tb)) {
      #pragma omp critical
      printf("S %llu %d\n", r, m);
      for (int j = 0; j < 3; j++) treeG(t, r + j * P3[m], m + 1, a);
      return;
    }
  }
  St s2 = {0}; int ok2 = cover2(r, m, tb, &s2);
  if (s2.work > W0 && m < mmax) {
    #pragma omp critical
    printf("S %llu %d\n", r, m);
    for (int j = 0; j < 3; j++) treeG(t, r + j * P3[m], m + 1, a);
    return;
  }
  a->w2 += s2.work; a->cw += s2.cw; a->chunks++; a->fail += !ok2;
  if (s2.work > W0) a->big++;
  emitLeaf(r, m, tb, ok2, s2.work);
}

static void dumpTask(Task *t) {
  if (!dumpf) return;
  #pragma omp critical(dump)
  {
    for (size_t i = 0; i < t->ns; i++) {
      Summ *s = &t->s[i];
      fprintf(dumpf, "%llu %llu %d %d %llu ", t->r, s->r, s->m, s->flags, t->rootWork + s->w1rel);
      for (int v = 0; v < TVN; v++) fprintf(dumpf, "%d,", s->Tv[v]);
      fprintf(dumpf, "\n");
    }
  }
}

static u64 nFallback, nFail;
static void finishTask(Task *t, Ad *a) {
  __atomic_fetch_add(&hbTasksDone, 1, __ATOMIC_RELAXED);
  if (t->flags) {
    #pragma omp atomic
    nFallback++;
    if (t->flags & TF_FAIL) {
      #pragma omp atomic
      nFail++;
    }
    tree(t->r, split, a);
  } else {
    qsort(t->s, t->ns, sizeof(Summ), cmpS);
    dumpTask(t);
    treeG(t, t->r, split, a);
  }
  if (!t->inStore) free(t->s);
  t->s = NULL; t->ns = 0; t->inStore = 0;
}

static void refTask(Task *t) {
  if (t->flags) return;
  Ref *R = calloc(1, sizeof(Ref));
  R->task = 0;
  u64 sub; short tv[TVN];
  refClass(R, 0, t->r, t->x, t->mk, t->n, 0, &sub, tv);
  t->flags |= R->flags; t->s = R->s; t->ns = R->ns; t->classes = R->classes;
  for (int d = 0; d < MAXLV; d++) for (int j = 0; j < 3; j++) { free(R->b[d][j].x); free(R->b[d][j].m); }
  free(R);
}

static int envi(const char *n, int dflt) { const char *s = getenv(n); return s ? atoi(s) : dflt; }

#ifndef NOGPU
// launch the tasks t[0..nt) on the GPU (asynchronously); returns gpu_launch's status
static TaskIn *bTin; static u64 *bX, *bM, *bMH; static size_t bTcap, bXcap;
static int gBlocks, gpuDead, gWideH; // gWideH: D > 64, the GPU reads the high mask words
static int launchTasks(Task **ts, int nt, int blocks) {
  if (gpuDead) return 2;
  if ((size_t)nt > bTcap) { bTcap = nt; bTin = realloc(bTin, sizeof(TaskIn) * bTcap); }
  size_t nin = 0;
  for (int i = 0; i < nt; i++) nin += ts[i]->n;
  if (nin > bXcap) { bXcap = nin; bX = realloc(bX, 8 * bXcap); bM = realloc(bM, 8 * bXcap); if (gWideH) bMH = realloc(bMH, 8 * bXcap); }
  size_t o = 0;
  for (int i = 0; i < nt; i++) {
    Task *t = ts[i];
    bTin[i].r = t->r; bTin[i].inOff = o; bTin[i].n = t->n; bTin[i].pad = 0;
    if (t->n) memcpy(bX + o, t->x, 8 * t->n);
    for (unsigned q = 0; q < t->n; q++) bM[o + q] = (u64)t->mk[q];
    if (gWideH) for (unsigned q = 0; q < t->n; q++) bMH[o + q] = (u64)(t->mk[q] >> 64);
    o += t->n;
  }
  int rc = gpu_launch(nt, bTin, bX, bM, bMH, nin ? nin : 1, blocks);
  if (rc == 2) { gpuDead = 1; fprintf(stderr, "al_gpu: GPU error, the remaining tasks run on the CPU reference\n"); }
  return rc;
}
static TaskOut *hOut; static size_t hOutCap;
static Summ *bStore; static size_t bStoreN, bStoreCap;
static double gpuMs, tWaitCopy; static u64 gpuSumm, gpuClasses, gpuHw, gpuDone, nRetry, nLaunch, nCpuRef, nOverflow;
// wait for the launch of ts[0..nt); distribute the summaries. Returns -1 on a GPU error (the
// tasks are untouched), else the number of tasks flagged TF_ARENA or TF_QUOTA, put in retry[]
static int collect(Task **ts, int nt, Task **retry) {
  if ((size_t)nt > hOutCap) { hOutCap = nt; hOut = realloc(hOut, sizeof(TaskOut) * hOutCap); }
  double ms, tc = omp_get_wtime(); u64 cnt;
  if (gpu_wait(hOut, nt, &cnt, &ms)) { gpuDead = 1; fprintf(stderr, "al_gpu: GPU error, the remaining tasks run on the CPU reference\n"); return -1; }
  gpuMs += ms; nLaunch++;
  if (cnt > gpu_pool_cap()) nOverflow++;
  u64 *off = malloc(sizeof(u64) * (nt ? nt : 1)); unsigned *num = malloc(sizeof(unsigned) * (nt ? nt : 1));
  size_t add = 0;
  for (int i = 0; i < nt; i++) {
    Task *t = ts[i];
    t->flags |= hOut[i].flags; t->hw = hOut[i].hw; t->classes = hOut[i].classes;
    if (t->hw > gpuHw) gpuHw = t->hw;
    num[i] = hOut[i].nsumm; off[i] = ~0ULL;
    if (!t->flags) { off[i] = bStoreN + add; add += num[i]; }
  }
  // the summaries of the completed tasks go to the batch store (pinned, reused across batches)
  if (bStoreN + add > bStoreCap) {
    size_t nc = bStoreN + add > bStoreCap * 3 / 2 ? bStoreN + add : bStoreCap * 3 / 2;
    Summ *ns = gpu_host_alloc(nc), *old = bStore;
    if (!ns) die("out of memory (summary store)");
    if (bStoreN) memcpy(ns, old, sizeof(Summ) * bStoreN);
    gpu_host_free(old); bStore = ns; bStoreCap = nc;
  }
  if (gpu_fetch(nt, off, num, bStore)) { gpuDead = 1; free(off); free(num); fprintf(stderr, "al_gpu: GPU error, the remaining tasks run on the CPU reference\n"); return -1; }
  for (int i = 0; i < nt; i++) {
    Task *t = ts[i];
    if (t->flags) continue;
    t->inStore = 1; t->soff = off[i]; t->ns = num[i]; t->s = NULL;
  }
  bStoreN += add;
  free(off); free(num);
  tWaitCopy += omp_get_wtime() - tc;
  int nr = 0;
  for (int i = 0; i < nt; i++) {
    Task *t = ts[i];
    gpuClasses += t->classes;
    if (!t->flags) { gpuSumm += t->ns; gpuDone++; continue; }
    if ((t->flags & (TF_ARENA | TF_QUOTA)) && !(t->flags & (TF_FAIL | TF_OVF))) { retry[nr++] = t; }
  }
  return nr;
}
// stage 1 of tasks the GPU could not do, by the CPU reference refTask (same summaries)
static void cpuRef(Task **ts, int n) {
  if (!n) return;
  nCpuRef += n;
  fprintf(stderr, "al_gpu: %d task(s) do not fit the GPU, stage 1 by the CPU reference:", n);
  for (int i = 0; i < n && i < 16; i++) fprintf(stderr, " r=%llu(n=%zu)", (unsigned long long)ts[i]->r, (size_t)ts[i]->n);
  fprintf(stderr, n > 16 ? " ...\n" : "\n");
  const char *ph = (const char *)gPhase; gPhase = "cpuref";
  #pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; i++) {
    __atomic_fetch_add(&hbCpuRefStarted, 1, __ATOMIC_RELAXED);
    double t1 = omp_get_wtime();
    ts[i]->flags &= ~(unsigned)(TF_ARENA | TF_QUOTA); refTask(ts[i]); // other flags: tree()
    __atomic_fetch_add(&hbCpuRefDone, 1, __ATOMIC_RELAXED);
    fprintf(stderr, "al_gpu: cpuref r=%llu done in %.0fs\n", (unsigned long long)ts[i]->r, omp_get_wtime() - t1);
  }
  gPhase = ph;
}
// run the tasks list[0..n) in launches of `group` tasks with min(blocks, group) blocks; the
// flagged ones go to arena[] (TF_ARENA) or quota[] (TF_QUOTA, or not launchable), the tasks of a
// failed GPU to cpu[]
static void runGroups(Task **list, int n, int group, int blocks, Task **arena, int *na, Task **quota, int *nq, Task **cpu, int *nc) {
  Task **tmp = malloc(sizeof(Task *) * (size_t)(n > 0 ? n : 1));
  for (int g0 = 0; g0 < n; g0 += group) {
    int gn = n - g0 < group ? n - g0 : group;
    Task **L = list + g0;
    for (int i = 0; i < gn; i++) L[i]->flags &= ~(unsigned)(TF_ARENA | TF_QUOTA); // prepTask's flags stay
    int rc = launchTasks(L, gn, blocks < gn ? blocks : gn), nr = 0;
    if (rc == 1) { for (int i = 0; i < gn; i++) quota[(*nq)++] = L[i]; continue; }
    if (rc == 0) nr = collect(L, gn, tmp);
    if (rc || nr < 0) { for (int i = 0; i < gn; i++) cpu[(*nc)++] = L[i]; continue; }
    for (int i = 0; i < nr; i++) { if (tmp[i]->flags & TF_ARENA) arena[(*na)++] = tmp[i]; else quota[(*nq)++] = tmp[i]; }
  }
  free(tmp);
}
// finish a batch (launched: its launch status): collect, then rerun the flagged tasks.
// TF_QUOTA (the summary pool, shared by the launch, overflowed): all of them again with all the
// blocks (each launch completes about a pool of summaries); the group size is halved only when
// a launch completes none of them. TF_ARENA: with 4x fewer blocks (4x the arena per block).
// Tasks that still do not fit (one task over the pool, or over the whole arena), and all tasks
// after a GPU error, get their stage 1 from the CPU reference.
static void finishGPU(Task **ts, int nt, int launched) {
  size_t sz = sizeof(Task *) * (size_t)(nt > 0 ? nt : 1);
  Task **ar = malloc(sz), **qu = malloc(sz), **cp = malloc(sz), **ar2 = malloc(sz), **qu2 = malloc(sz);
  int na = 0, nq = 0, nc = 0;
  bStoreN = 0; // the previous batch is finished
  if (launched == 0) {
    Task **tmp = malloc(sz);
    int nr = collect(ts, nt, tmp);
    if (nr < 0) for (int i = 0; i < nt; i++) cp[nc++] = ts[i];
    else for (int i = 0; i < nr; i++) { if (tmp[i]->flags & TF_ARENA) ar[na++] = tmp[i]; else qu[nq++] = tmp[i]; }
    free(tmp);
  } else if (launched == 1) { for (int i = 0; i < nt; i++) qu[nq++] = ts[i]; }
  else for (int i = 0; i < nt; i++) cp[nc++] = ts[i];
  int group = nt, blocks = gBlocks;
  for (int round = 0; (na || nq) && round < 200; round++) {
    nRetry += na + nq;
    int na2 = 0, nq2 = 0;
    if (nq) {
      int g = group < nq ? group : nq;
      runGroups(qu, nq, g, gBlocks, ar2, &na2, qu2, &nq2, cp, &nc);
      if (nq2 == nq) { // no progress
        if (g == 1) { for (int i = 0; i < nq2; i++) cp[nc++] = qu2[i]; nq2 = 0; }
        else group = g / 2;
      }
    }
    if (na) {
      if (blocks == 1) { for (int i = 0; i < na; i++) cp[nc++] = ar[i]; }
      else {
        blocks = blocks / 4 > 0 ? blocks / 4 : 1;
        runGroups(ar, na, na, blocks, ar2, &na2, qu2, &nq2, cp, &nc);
      }
    }
    Task **t;
    t = ar; ar = ar2; ar2 = t; na = na2;
    t = qu; qu = qu2; qu2 = t; nq = nq2;
  }
  for (int i = 0; i < na; i++) cp[nc++] = ar[i];
  for (int i = 0; i < nq; i++) cp[nc++] = qu[i];
  cpuRef(cp, nc);
  for (int i = 0; i < nt; i++) if (ts[i]->inStore) ts[i]->s = bStore + ts[i]->soff;
  free(ar); free(qu); free(cp); free(ar2); free(qu2);
}
#endif

#ifndef NOGPU
static int nextBatch(int lo, int nt, int bmax, u64 pool, double fill) {
  int n = bmax;
  if (gpuDone) {
    double avg = (double)gpuSumm / gpuDone, want = fill * (double)pool / (avg > 1 ? avg : 1);
    if (want < 32) want = 32; // keep the GPU busy; an overflow only costs a retry
    if (want < n) n = (int)want;
  }
  return n < nt - lo ? n : nt - lo;
}
#endif
static int cmpU64(const void *a, const void *b) {
  u64 x = *(const u64 *)a, y = *(const u64 *)b;
  return x < y ? -1 : x > y;
}
static int cmpTaskN(const void *a, const void *b) {
  const Task *x = a, *y = b;
  return x->n > y->n ? -1 : x->n < y->n;
}

// ---------- Amano lookahead tables (PRUNE, PRUNE_H, PRUNE_SELFTEST) ----------
// G_h(x) = max over edge paths of length <= h from x of the prefix maximum of Q #odd - P #edges
// (the deficit decrease; edges n -> 2n always, n -> (2n - 1)/3 iff n = 2, 8 mod 9) depends on
// x mod 3^(h+1) only; pgT[h] holds it for all residues (DP over depth, int16, host only).
// In the class DFS an entry's integer is known only mod 3 (x + 3 2^k T over the future class
// digits T; the stored x is the T = 0 representative), so only the lift maxima
// LM[c][h] = max_{x = c mod 3} G_h(x) may be used; they are max(0, (h - s_c)(Q - P) - s_c P) with
// s_c the doublings forced before the first odd move (s_1 = 1, s_2 = 0), i.e. the depth-1 rule
// dm1v below plus the all-odd chain that useful() already encodes. PRUNE_H > 1 builds and checks
// deeper tables but gives the same pruning.
static int pruneH = 1, pruneS2 = 0;
static short *pgT[13];
static u64 pP3h[15];
static int gDfs(u64 n, int h) { // explicit DFS (self-test)
  int best = 0;
  if (h == 0) return 0;
  int a = gDfs(2 * n, h - 1) - P; if (a > best) best = a;
  if (n % 9 == 2 || n % 9 == 8) { int b = gDfs((2 * n - 1) / 3, h - 1) + Q - P; if (b > best) best = b; }
  return best;
}
static int sForced(int c) { // min doublings from a residue c mod 3 (over its lifts mod 9) to a node 2, 8 mod 9
  int best = 99;
  for (int u = c; u < 9; u += 3) { int x = u, s = 0; while (x != 2 && x != 8 && s < 9) { x = 2 * x % 9; s++; } if (s < best) best = s; }
  return best;
}
static void buildPrune(void) {
  double t0 = omp_get_wtime();
  const char *hs = getenv("PRUNE_H"); pruneH = hs ? atoi(hs) : 1;
  if (pruneH < 0 || pruneH > 12) die("needs 0 <= PRUNE_H <= 12");
  pP3h[0] = 1; for (int i = 1; i < 15; i++) pP3h[i] = 3 * pP3h[i - 1];
  pruneS1 = sForced(1); pruneS2 = sForced(2);
  if (pruneH >= 1) {
    pgT[0] = calloc(3, sizeof(short));
    for (int h = 1; h <= pruneH; h++) {
      u64 M = pP3h[h + 1], Mp = pP3h[h];
      short *t = malloc(sizeof(short) * M), *p = pgT[h - 1];
      for (u64 x = 0; x < M; x++) {
        int best = 0, a = p[(2 * x) % Mp] - P; if (a > best) best = a;
        if (x % 9 == 2 || x % 9 == 8) { int b = p[((2 * x - 1) / 3) % Mp] + Q - P; if (b > best) best = b; }
        if (best > 32767) die("Amano table overflows int16");
        t[x] = (short)best;
      }
      pgT[h] = t;
      int LM[3] = {0, 0, 0};
      for (u64 x = 0; x < M; x++) if (t[x] > LM[x % 3]) LM[x % 3] = t[x];
      for (int c = 1; c <= 2; c++) {
        int s = c == 1 ? pruneS1 : pruneS2, f = (h - s) * (Q - P) - s * P;
        if (f < 0) f = 0;
        if (LM[c] != f) { fprintf(stderr, "al_gpu: Amano LM[%d][%d] = %d, closed form %d\n", c, h, LM[c], f); die("Amano lift maxima differ from the closed form"); }
      }
      if (LM[0] != 0) die("Amano table: a residue 0 mod 3 has a gain");
    }
    if (pruneS1 != 1 || pruneS2 != 0) die("forced doublings s1 != 1 or s2 != 0");
  }
  // dm1v[c]: a child of weight c made at a node 2 mod 9 (deficit dc <= dmaxv[c]) is kept iff
  // dc <= dm1v[c] (al_vec's pruneKeep1 with T = Tbig): dc + (s1 + 1) P - Q <= dmaxv[c + 1]
  // (dmaxv is monotone). No pruning for c >= Lmax (c + 1 > Lmax), as in pruneKeep1: al_vec's
  // frontier() extends past weight Lmax, where such children can still close.
  for (int c = 0; c < 64; c++) {
    int nx = c + 1 < 64 ? dmaxv[c + 1] : 0, v = nx + Q - (pruneS1 + 1) * P;
    dm1v[c] = PRUNE && c < Lmax && v < dmaxv[c] ? v : dmaxv[c];
    if (dm1v[c] > dmaxv[c]) die("dm1v > dmaxv");
  }
  fprintf(stderr, "al_gpu: prune H=%d table %.3fs s1=%d s2=%d%s\n", PRUNE ? pruneH : 0, omp_get_wtime() - t0, pruneS1, pruneS2, PRUNE ? "" : " (off)");
}

// chain-child liveness by direct simulation of the child's next level (lifts u of its class c mod 3)
static int simAlive(int c, int dc, int w) {
  if (dc > dmaxv[w + 1]) return 0;
  for (int u = c; u < 9; u += 3) {
    int d = dc + I0[u] * P;
    int y = (u << I0[u]) % 9; if (y != 2 && y != 8) continue;
    if (d + P <= Q || (w + 2 <= Lmax && useful(d + P - Q, w + 2, Tbig))) return 1;
  }
  return 0;
}
static int pruneSelftest(void) {
  long bad = 0, n = 0;
  if (pruneH < 1) { fprintf(stderr, "al_gpu: PRUNE_SELFTEST needs PRUNE_H >= 1\n"); return 1; }
  // (i) DP == explicit DFS, (ii) lift invariance
  u64 rs = 0x9E3779B97F4A7C15ULL;
  for (int h = 1; h <= pruneH && h <= 8; h++) {
    u64 M = pP3h[h + 1];
    for (u64 x = 0; x < M; x++) {
      n++; if (gDfs(x, h) != pgT[h][x]) { if (bad++ < 10) fprintf(stderr, "  (i) h=%d x=%llu dp=%d dfs=%d\n", h, x, pgT[h][x], gDfs(x, h)); }
      if (x % 7 == 0) {
        rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17;
        u64 t = 1 + rs % 1000000007ULL;
        n++; if (gDfs(x + t * M, h) != pgT[h][x]) { if (bad++ < 10) fprintf(stderr, "  (ii) h=%d x=%llu t=%llu\n", h, x, t); }
      }
    }
  }
  long b1 = bad; // (iii) was asserted in buildPrune
  // (iv) the table rule == the direct simulation; al_vec's pruneKeep1 == the table rule
  int savedP = PRUNE; PRUNE = 1;
  for (int w = split - 1; w <= Lmax - 1; w++)
    for (int dc = 1; dc <= Tbig + 2 * P; dc++) {
      n += 3;
      // w + 2 > Lmax: no pruning (the table must equal dmaxv there)
      int tab = dc <= dm1v[w + 1], sim = w + 2 <= Lmax ? simAlive(1, dc, w) : dc <= dmaxv[w + 1];
      int av = dc <= dmaxv[w + 1] && pruneKeep1(dc, w, Tbig);
      if (tab != sim || av != tab) { if (bad++ < 20) fprintf(stderr, "  (iv) type1 w=%d dc=%d table=%d sim=%d al_vec=%d\n", w, dc, tab, sim, av); }
      if (w + 2 <= Lmax && simAlive(2, dc, w) != (dc <= dmaxv[w + 1])) { if (bad++ < 20) fprintf(stderr, "  (iv) type2 w=%d dc=%d sim=%d dmax=%d\n", w, dc, simAlive(2, dc, w), dmaxv[w + 1]); }
    }
  long b2 = bad - b1;
  // (v) the kept steps form a prefix: every old-rule step at or after the first failing type-1 step is dead
  for (int w = split - 1; w <= Lmax - 1; w++)
    for (int d0 = 1; d0 <= Tbig + 2 * P; d0++)
      for (int g0 = 2; g0 <= 4; g0 += 2) {
        int dm = dmaxv[w + 1], dm1 = dm1v[w + 1], dd = d0, g = g0, c = 0;
        while (dd <= (g == 2 ? dm1 : dm)) { c++; dd += g * P; g = 6 - g; }
        for (int q = c; dd <= dm; q++) { // old rule continues
          n++;
          if (dd >= 1 && simAlive(g == 2 ? 1 : 2, dd, w)) { if (bad++ < 30) fprintf(stderr, "  (v) w=%d d0=%d g0=%d step %d (kept %d) alive\n", w, d0, g0, q, c); }
          dd += g * P; g = 6 - g;
        }
      }
  PRUNE = savedP;
  fprintf(stderr, "al_gpu: PRUNE_SELFTEST %s checks=%ld bad=%ld (tables %ld, rule %ld, prefix %ld) H=%d P=%d Q=%d D=%d Lmax=%d Tbig=%d\n",
          bad ? "FAIL" : "PASS", n, bad, b1, b2, bad - b1 - b2, pruneH, P, Q, D, Lmax, Tbig);
  return bad ? 1 : 0;
}

int main(int argc, char **argv) {
  pruneInit();
  if (!getenv("TREE")) return al_vec_main(argc, argv);
  P = atoi(argv[1]); Q = atoi(argv[2]); D = atoi(argv[3]); split = atoi(argv[4]); Lmax = atoi(argv[5]);
  Tbig = atoi(argv[6]); pruneTab(Tbig); int sample = atoi(argv[7]);
  sscanf(getenv("TREE"), "%llu %d", &W0, &mmax);
  P3[0] = 1; for (int i = 1; i <= 40; i++) P3[i] = P3[i - 1] * 3;
  int off = getenv("OFFSET") ? atoi(getenv("OFFSET")) : 0;
  Ad tot = {0}; double t0 = omp_get_wtime();
  printf("# TREE P=%d Q=%d D=%d split=%d Lmax=%d Tbig=%d W0=%llu mmax=%d sample=%d offset=%d\n",
         P, Q, D, split, Lmax, Tbig, W0, mmax, sample, off);
  if (D < 1 || D > DMAXG || D > DMAXV) die("needs 1 <= D <= 120 (the mask width DMAXG = 128; al_vec's u128 entries)");
  if (Lmax - split + 2 > K3) die("needs Lmax - split + 2 <= K3 (x mod 3^K3)");
  M3g = 1; for (int i = 0; i < K3; i++) M3g *= 3;
  P2Mg[0] = 1; for (int i = 1; i < DMAXG + 8; i++) P2Mg[i] = 2 * P2Mg[i - 1] % M3g;
  if (Lmax > TVN + 1 || Lmax + 1 >= 64 || Lmax - split + 2 > MAXLV || split < 2) die("needs split >= 2, Lmax <= TVN + 1, Lmax - split + 2 <= MAXLV");
  if (Q <= P || mmax > 40) die("needs Q > P, mmax <= 40");
  useGPU = envi("GPU", 1); checkN = envi("CHECK", 0); s2cap = envi("S2CAP", 0);
  if (getenv("DUMP")) dumpf = fopen(getenv("DUMP"), "w");
#ifdef NOGPU
  useGPU = 0;
#endif
  // useful(d, w, Tbig) for d >= 1 is d <= dmax[w] (monotone in d)
  for (int w = 1; w <= Lmax; w++) {
    int dm = 0;
    for (int d = 1; d <= Tbig + 1; d++) {
      int u = useful(d, w, Tbig);
      if (u && d != dm + 1) die("useful() not monotone in d");
      if (u) dm = d;
    }
    dmaxv[w] = dm;
  }
  buildPrune();
  if (envi("PRUNE_SELFTEST", 0)) return pruneSelftest();
  // SKIP=<file> (resume after an interruption): the tasks whose root classes (level `split`) are
  // listed in the file, one per line, are not run, and the levels above `split` are not printed again
  const char *skipf = getenv("SKIP");
  u64 *skip = NULL; size_t nskip = 0;
  if (skipf) {
    FILE *f = fopen(skipf, "r");
    if (!f) die("cannot open the SKIP file");
    size_t cap = 1024; unsigned long long v;
    skip = malloc(sizeof(u64) * cap);
    while (fscanf(f, "%llu", &v) == 1) {
      if (nskip == cap) { cap *= 2; skip = realloc(skip, sizeof(u64) * cap); }
      skip[nskip++] = v;
    }
    fclose(f);
    qsort(skip, nskip, sizeof(u64), cmpU64);
  }
  top(1, 1, off == 0 && !skipf, &tot); top(2, 1, off == 0 && !skipf, &tot);
  fflush(stdout);
  int nt = 0;
  for (int c = off; c < ntk; c += sample) nt++;
  Task *T = calloc(nt ? nt : 1, sizeof(Task));
  for (int i = 0; i < nt; i++) { T[i].c = off + i * sample; T[i].r = tk[off + i * sample]; }
  if (skipf) {
    int k = 0;
    for (int i = 0; i < nt; i++) if (!bsearch(&T[i].r, skip, nskip, sizeof(u64), cmpU64)) T[k++] = T[i];
    fprintf(stderr, "al_gpu: SKIP %zu roots listed, %d of %d tasks skipped, %d to run\n", nskip, nt - k, nt, k);
    nt = k;
  }
  double tp = omp_get_wtime(); (void)tp;
  if (!useGPU) {
    #pragma omp parallel
    {
      Ad a = {0};
      #pragma omp for schedule(dynamic, 1)
      for (int i = 0; i < nt; i++) {
        prepTask(&T[i]); refTask(&T[i]);
        free(T[i].x); free(T[i].mk); T[i].x = NULL; T[i].mk = NULL;
        finishTask(&T[i], &a);
      }
      #pragma omp critical
      { tot.w1 += a.w1; tot.w2 += a.w2; tot.cw += a.cw; tot.chunks += a.chunks; tot.big += a.big; tot.fail += a.fail; }
    }
  }
#ifndef NOGPU
  else {
    // order: largest root frontier first (sizes from a first pass)
    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < nt; i++) { St s = {0}; Ent *f; int n = frontier(T[i].r, split, &f, &s, 1); free(f); T[i].n = n > 0 ? n : 0; }
    qsort(T, nt, sizeof(Task), cmpTaskN);
    int bmax = envi("GPU_BATCH", 1024); if (bmax < 1) bmax = 1;
    u64 inCap = 0; // the largest batch input: the first bmax tasks (largest first)
    for (int i = 0; i < nt && i < bmax; i++) inCap += T[i].n;
    for (int i = 0; i < nt; i++) T[i].n = 0;
    GParams gp; memset(&gp, 0, sizeof gp);
    gp.P = P; gp.Q = Q; gp.D = D; gp.Lmax = Lmax; gp.split = split; gp.mmax = mmax;
    for (int w = 0; w < 64; w++) gp.dmax[w] = w <= Lmax ? dmaxv[w] : 0;
    for (int w = 0; w < 64; w++) gp.dmax1[w] = w <= Lmax + 1 ? dm1v[w] : 0;
    for (int i = 0; i <= 40; i++) gp.P3[i] = P3[i];
    gp.M3 = M3g; memcpy(gp.P2M, P2Mg, sizeof P2Mg);
    u64 pool = getenv("GPU_REC") ? strtoull(getenv("GPU_REC"), 0, 10) : 8000000ULL;
    u64 arena = getenv("GPU_ARENA") ? strtoull(getenv("GPU_ARENA"), 0, 10) : 0;
    u64 perBlock = getenv("GPU_ARENA_BLOCK") ? strtoull(getenv("GPU_ARENA_BLOCK"), 0, 10) : 600000ULL;
    gBlocks = envi("GPU_BLOCKS", 272); if (gBlocks < 1) gBlocks = 1;
    gWideH = D > 64;
    if (gpu_init(&gp, arena, perBlock, gBlocks, pool, inCap, bmax)) {
      gpuDead = 1; fprintf(stderr, "al_gpu: GPU initialization failed, stage 1 by the CPU reference\n");
    }
    if (!gpuDead) { // the batch store (pinned; a batch is sized to fill about GPU_FILL of a pool)
      bStoreCap = pool + pool / 4; bStore = gpu_host_alloc(bStoreCap);
      if (!bStore) die("out of memory (summary store)");
    }
    // batch sizes: about half a pool of summaries per batch, from the average of the GPU-done
    // tasks so far (an overestimate later on: the tasks come largest first); the first batch is one wave
    double fill = getenv("GPU_FILL") ? atof(getenv("GPU_FILL")) : 0.5;
    fprintf(stderr, "al_gpu: %d tasks, batch<=%d, blocks=%d arena/block=%llu (%d B/entry) pool=%llu input=%llu, prep %.1fs\n",
            nt, bmax, gBlocks, gpuDead ? 0 : gpu_arena_total() / gBlocks, gpuDead ? 0 : gpu_entry_bytes(), pool, inCap, omp_get_wtime() - tp);
    Task **ptr = malloc(sizeof(Task *) * (nt ? nt : 1));
    for (int i = 0; i < nt; i++) ptr[i] = &T[i];
    double tq = omp_get_wtime();
    hbT0 = tq;
    static int hbS; hbS = envi("HEARTBEAT", 300);
    if (hbS > 0) { pthread_t th; if (pthread_create(&th, NULL, heartbeat, &hbS) == 0) pthread_detach(th); }
    // pipeline: prep(b+1) and stage 2 of b on the CPU while the GPU runs the next batch
    int lo = 0, n0 = nt ? (bmax < gBlocks ? bmax : gBlocks) : 0, b = 0, st = 0;
    if (n0 > nt) n0 = nt;
    if (n0) {
      #pragma omp parallel for schedule(dynamic, 4)
      for (int i = 0; i < n0; i++) prepTask(ptr[i]);
      st = launchTasks(ptr, n0, gBlocks);
    }
    while (lo < nt) {
      int n = n0, lo1 = lo + n;
      int n1 = lo1 < nt ? nextBatch(lo1, nt, bmax, pool, fill) : 0;
      if (n1) {
        #pragma omp parallel for schedule(dynamic, 4)
        for (int i = 0; i < n1; i++) prepTask(ptr[lo1 + i]);
      }
      double tw = omp_get_wtime();
      gPhase = "gpu+retries";
      finishGPU(ptr + lo, n, st);
      gPhase = "stage2";
      double tw2 = omp_get_wtime();
      for (int i = 0; i < n; i++) { free(ptr[lo + i]->x); free(ptr[lo + i]->mk); ptr[lo + i]->x = NULL; ptr[lo + i]->mk = NULL; }
      if (n1) st = launchTasks(ptr + lo1, n1, gBlocks);
      #pragma omp parallel
      {
        Ad a = {0};
        #pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < n; i++) finishTask(ptr[lo + i], &a);
        #pragma omp critical
        { tot.w1 += a.w1; tot.w2 += a.w2; tot.cw += a.cw; tot.chunks += a.chunks; tot.big += a.big; tot.fail += a.fail; }
      }
      fflush(stdout);
      b++; hbBatches = b; gPhase = "gpu";
      fprintf(stderr, "al_gpu: batch %d tasks=%d done=%d/%d gpu=%.1fs(total) wait=%.1fs stage2=%.1fs summ=%llu classes=%llu hw=%llu (collect %.1fs) launches=%llu overflow=%llu retry=%llu cpuref=%llu fallback=%llu t=%.0fs\n",
              b, n, lo1, nt, gpuMs / 1000, tw2 - tw, omp_get_wtime() - tw2, gpuSumm, gpuClasses, gpuHw, tWaitCopy, nLaunch, nOverflow, nRetry, nCpuRef, nFallback, omp_get_wtime() - tq);
      lo = lo1; n0 = n1;
    }
  }
#endif
  if (dumpf) fclose(dumpf);
  fprintf(stderr, "al_gpu: fallback tasks=%llu (fail %llu) missing=%llu check=%llu bad=%llu\n", nFallback, nFail, nMissing, nCheck, nCheckBad);
  printf("# done tasks=%d stage1=%llu kernel=%llu leaves=%llu overW0=%llu fail=%llu time=%.0fs\n",
         ntk, tot.w1, tot.w2, tot.chunks, tot.big, tot.fail, omp_get_wtime() - t0);
  return tot.fail || nCheckBad ? 1 : 0;
}
