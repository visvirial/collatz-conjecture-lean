// amano_core.h -- shared host/device arithmetic and the single node-visit function for
// amano_gpu (GPU re-implementation of K. Amano's make_cert.c certificate search).
//
// Node values s are represented as s = q*B + r with B = 3^39, 0 <= r < B, q a u64.
// For l0 <= 37 every visited node satisfies s < 6^38 < 2^98.3, hence q < 2^37 and all
// intermediates below fit in u64 without wrap (see README.md).
// Every residue we need (mod 3^j, j <= 16) equals r mod 3^j because 3^j | B.
#pragma once
#include <stdint.h>

typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned char u8;

#if defined(__CUDACC__)
#define AHD __host__ __device__ __forceinline__
#else
#define AHD static inline
#endif

#define AM_B   4052555153018976267ULL   /* 3^39 */
#define AM_B38 1350851717672992089ULL   /* 3^38 */
#define AM_INV3 0xAAAAAAAAAAAAAAABULL   /* 3^-1 mod 2^64 */
#define AM_P16 43046721ULL               /* 3^16 */
#define AM_P14 4782969ULL                /* 3^14 */
#define AM_P10 59049ULL                  /* 3^10 */
#define AM_P6  729ULL                    /* 3^6  */

// visit() result codes
#define V_NONE   0
#define V_STEP   1   /* step child (2s-1)/3 exists */
#define V_DBL    2   /* dbl child 2s exists */
#define V_ACCEPT 4   /* node accepted; rank = k, terminal in (tq, tr) */

AHD u64 am_mulhi(u64 a, u64 b) {
#if defined(__CUDA_ARCH__)
  return __umul64hi(a, b);
#else
  return (u64)(((unsigned __int128)a * b) >> 64);
#endif
}

template <typename T>
AHD T am_ld(const T *p) {
#if defined(__CUDA_ARCH__)
  return __ldg(p);
#else
  return *p;
#endif
}

// s -> 2s
AHD void am_dbl(u64 &q, u64 &r) {
  u64 r2 = r * 2, q2 = q * 2;
  if (r2 >= AM_B) { r2 -= AM_B; q2++; }
  q = q2; r = r2;
}
// s -> s/2 (s even)
AHD void am_undbl(u64 &q, u64 &r) {
  if ((q & 1) == 0) { q >>= 1; r >>= 1; }
  else { q = (q - 1) >> 1; r = (r + AM_B) >> 1; }
}
// s -> (2s-1)/3 (s = 2 mod 3). 2r-1 is divisible by 3, so the mod-2^64 product with 3^-1 is exact.
AHD void am_stp(u64 &q, u64 &r) {
  u64 r1 = (2 * r - 1) * AM_INV3;
  u64 c = 2 * q;
  u64 q2 = am_mulhi(c, AM_INV3) >> 1;   /* floor(c/3), exact for all u64 c */
  u64 m = c - 3 * q2;                   /* c mod 3 */
  u64 r2 = r1 + m * AM_B38;             /* (m*B + 2r - 1)/3 = m*3^38 + (2r-1)/3 */
  if (r2 >= AM_B) { r2 -= AM_B; q2++; }
  q = q2; r = r2;
}
// s -> (3s+1)/2 (inverse of am_stp)
AHD void am_unstp(u64 &q, u64 &r) {
  u64 u = 3 * r + 1;                    /* < 3B < 2^63.4 */
  u64 a = (u64)(u >= AM_B) + (u64)(u >= 2 * AM_B);
  u64 b = u - a * AM_B;
  u64 Q = 3 * q + a;
  if ((Q & 1) == 0) { q = Q >> 1; r = b >> 1; }
  else { q = (Q - 1) >> 1; r = (b + AM_B) >> 1; }
}
// r mod 27 via 32-bit halves (2^32 = 22 mod 27)
AHD u32 am_m27(u64 r) {
  u32 hi = (u32)(r >> 32), lo = (u32)r;
  return ((hi % 27u) * 22u + lo % 27u) % 27u;
}

// Does the dbl child of a non-accepted, non-pruned node at depth k with s mod 27 = m exist?
AHD bool am_dbl_ok(int k, int l2, u32 m) {
  return (m % 3u != 0) && (k < l2 - 4 || m == 13u || m == 22u);
}
AHD bool am_step_ok(u32 m) {
  u32 m9 = m % 9u;
  return m9 == 2u || m9 == 8u;
}

struct AmTables {
  const u8 *E16, *E14, *E10, *E6;
};

// The single node-visit function. Decides everything about node (s, k, w)
// for an item of level l0. Returns V_ACCEPT (rank k, terminal in tq/tr) or a children
// mask (V_STEP | V_DBL), possibly V_NONE.
AHD int am_visit(int l0, int k, int w, u64 q, u64 r, const AmTables &T, u64 &tq, u64 &tr) {
  const int l2 = 2 * l0, kfin = l2 - 2;
  if (k == kfin) {
    if (2 * w >= k) { tq = q; tr = r; return V_ACCEPT; }                 /* rule (i) */
    if (w >= l0 - 2) {                                                   /* rule (ii) */
      u32 m = am_m27(r);
      if (m == 17u || m == 26u) {
        u64 a = q, b = r; am_stp(a, b); am_stp(a, b);
        tq = a; tr = b; return V_ACCEPT;
      }
    }
    return V_NONE;
  }
  if (w < k - l0) return V_NONE;                                          /* rule a */
  if (k != 0 && 2 * w >= k) { tq = q; tr = r; return V_ACCEPT; }          /* rule b */
  {                                                                        /* rule c */
    const int t = k - 2 * w - 1;
    if (k == l2 - 16) { if (t > (int)am_ld(&T.E16[r % AM_P16])) return V_NONE; }
    else if (k == l2 - 14) { if (t > (int)am_ld(&T.E14[r % AM_P14])) return V_NONE; }
    else if (k == l2 - 10) { if (t > (int)am_ld(&T.E10[r % AM_P10])) return V_NONE; }
    else if (k == l2 - 6) { if (t > (int)am_ld(&T.E6[r % AM_P6])) return V_NONE; }
  }
  const u32 m = am_m27(r);
  int res = V_NONE;
  if (am_step_ok(m)) res |= V_STEP;
  if (am_dbl_ok(k, l2, m)) res |= V_DBL;
  return res;
}
