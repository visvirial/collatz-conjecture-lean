// Planner for the verification up to 2^40: an exact mirror of Collatz.resExt8
// (Collatz/Big40Defs.lean). For every top-level residue r < 2^j0 it walks the sieve tree of
// depth d (cert j r at each node), and at the leaves (level k = j0 + d) runs kdesc8 for every
// n = 2^k m + r, M0 <= m < M1, in blocks of 8 accelerated steps, as the kernel does.
//
// Usage:
//   plan40 j0 d M0 M1 fuel cost-target [rlo rhi]
// Without rlo/rhi: all r < 2^j0; prints one line per declaration "lo len cost" (greedy
// cost-balanced ranges of top-level residues, cost in model microseconds, see below) and a
// summary on stderr. With rlo/rhi: one line per residue "r certIters leaves nums blocks
// maxBlocks" (for calibration).
// Exit status 1 if some n needs more than `fuel` blocks (then fuel must be raised).
//
// Cost model (microseconds of kernel time on the reference desktop, fitted on test chunks):
//   W_ITER per certAux iteration, W_NUM per checked n, W_BLK per kstep8 block.
#include <stdio.h>
#include <stdlib.h>
#include <omp.h>
typedef unsigned __int128 u128;
#ifndef W_ITER
#define W_ITER 32.0
#endif
#ifndef W_NUM
#define W_NUM 30.0
#endif
#ifndef W_BLK
#define W_BLK 20.0
#endif
static long M0, M1, fuel;
static u128 A8[256], B8[256];
typedef struct { long iters, leaves, nums, blocks, maxb, over; } St;

static int cert(int k, u128 r, St *s) {
  u128 K = (u128)1 << k, a = K, b = r;
  for (int f = 0; f < 2 * k + 1; f++) {
    s->iters++;
    if (a % 2) return 0;
    if (b % 2 == 0) { a /= 2; b /= 2; } else { a = 3 * a; b = 3 * b + 1; }
    if (a < K && b <= r) return 1;
  }
  return 0;
}
static void desc8(u128 n, St *s) {
  u128 x = n;
  for (long f = 1; f <= fuel; f++) {
    unsigned i = (unsigned)(x & 255);
    x = A8[i] * (x >> 8) + B8[i];
    if (x < n) { s->blocks += f; if (f > s->maxb) s->maxb = f; return; }
  }
  s->blocks += fuel; s->over++;
}
static void sieve(int d, int j, u128 r, St *s) {
  if (cert(j, r, s)) return;
  if (d == 0) {
    s->leaves++;
    for (long m = M0; m < M1; m++) { s->nums++; desc8(((u128)m << j) + r, s); }
    return;
  }
  sieve(d - 1, j + 1, r, s);
  sieve(d - 1, j + 1, r + ((u128)1 << j), s);
}
static double cost(const St *s) {
  return W_ITER * s->iters + W_NUM * s->nums + W_BLK * s->blocks;
}
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: plan40 j0 d M0 M1 fuel cost-target [rlo rhi]\n"); return 2; }
  int j0 = atoi(argv[1]), d = atoi(argv[2]);
  M0 = atol(argv[3]); M1 = atol(argv[4]); fuel = atol(argv[5]);
  double target = atof(argv[6]);
  for (int r = 0; r < 256; r++) {
    u128 x = r, a = 1;
    for (int i = 0; i < 8; i++) { if (x % 2) { x = (3 * x + 1) / 2; a *= 3; } else x /= 2; }
    A8[r] = a; B8[r] = x;
  }
  if (argc >= 9) {
    long rlo = atol(argv[7]), rhi = atol(argv[8]);
    long over = 0;
    for (long r = rlo; r < rhi; r++) {
      St s = {0};
      sieve(d, j0, (u128)r, &s);
      over += s.over;
      printf("%ld %ld %ld %ld %ld %ld\n", r, s.iters, s.leaves, s.nums, s.blocks, s.maxb);
    }
    return over != 0;
  }
  long R = 1L << j0;
  float *c = malloc(sizeof(float) * R);
  if (!c) { perror("malloc"); return 2; }
  St tot = {0};
  #pragma omp parallel
  {
    St t = {0};
    #pragma omp for schedule(dynamic, 4096)
    for (long r = 0; r < R; r++) {
      St s = {0};
      sieve(d, j0, (u128)r, &s);
      c[r] = (float)cost(&s);
      t.iters += s.iters; t.leaves += s.leaves; t.nums += s.nums; t.blocks += s.blocks;
      t.over += s.over; if (s.maxb > t.maxb) t.maxb = s.maxb;
    }
    #pragma omp critical
    {
      tot.iters += t.iters; tot.leaves += t.leaves; tot.nums += t.nums; tot.blocks += t.blocks;
      tot.over += t.over; if (t.maxb > tot.maxb) tot.maxb = t.maxb;
    }
  }
  // greedy cost-balanced declarations (deterministic: sequential over r)
  long ndecl = 0, lo = 0; double acc = 0, maxc = 0, maxr = 0;
  for (long r = 0; r < R; r++) {
    if (c[r] > maxr) maxr = c[r];
    if (acc > 0 && acc + c[r] > target) {
      printf("%ld %ld %.0f\n", lo, r - lo, acc);
      if (acc > maxc) maxc = acc;
      ndecl++; lo = r; acc = 0;
    }
    acc += c[r];
  }
  printf("%ld %ld %.0f\n", lo, R - lo, acc);
  if (acc > maxc) maxc = acc;
  ndecl++;
  fprintf(stderr,
          "j0=%d d=%d M0=%ld M1=%ld fuel=%ld: certIters=%ld leaves=%ld nums=%ld blocks=%ld "
          "maxBlocks=%ld overFuel=%ld | model cost %.1f CPU-h, %ld declarations, max decl %.1f s, "
          "max residue %.1f s\n",
          j0, d, M0, M1, fuel, tot.iters, tot.leaves, tot.nums, tot.blocks, tot.maxb, tot.over,
          cost(&tot) / 3.6e9, ndecl, maxc / 1e6, maxr / 1e6);
  return tot.over != 0;
}
