// al_cert.c: certificates for the version 3 kernel check (Collatz/LSA/V3.lean).
//
// gcc -O2 -fopenmp -o al_cert scripts/al_cert.c
// ./al_cert P Q H [cost|x7|x7cost] < leaves   (H = closer heuristic, 1 or 2; al.yml uses 2)
//   Input: leaf lines `L r m ok work T_1,T_2,...` of a prefix tree (scripts/al_vec.c TREE mode or
//   al_gpu), other lines are ignored. The bands are trimmed as in scripts/gen_al.py.
//   For every leaf, the version 2 kernel search (Collatz/LSA/V2.lean, fuel 64) is mirrored with
//   full frontiers; at every edge (class, child digit) we record which frontier entries are
//   *needed*: on a closed child one closing entry, on an open child the parents of the entries
//   needed below it. The version 3 check only extends the selected entries of each edge, given as
//   bit masks over its own (filtered) frontier.
//   Output, one line per leaf, in input order:
//     C r m v2steps v3steps scan | pm_1 ... pm_{m-1} | tree
//   where pm_i are the hex masks of the descent edges and tree is the preorder token list of the
//   cover tree: `N m0 s0 m1 s1 m2 s2` with s = `L` (closed child) or a subtree. v2steps mirrors
//   the version 2 kernel work (as the `work` of the tree; checked), v3steps the work of the
//   version 3 search on the selected entries, scan the number of frontier entries whose mask bit is
//   read (the selection itself). Totals on stderr.
//   Heuristics for the closing entry of a closed child: 1 = the first in list order (version 2),
//   2 = prefer an entry already needed by an open sibling, then the first. Both give sound
//   certificates of about the same cost; the choice changes the masks, so a check split over
//   several runs must use the same H in all of them (al.yml passes H = 2 explicitly).
//   With the argument `cost`, only the heads `C r m v2steps v3steps scan` are printed (no masks,
//   no tree): the version 3 costs that scripts/gen_al.py --costs packs the modules by. The
//   output is deterministic: it depends only on the input lines, P, Q and H (not on the number
//   of threads). Exit status 1 if a leaf fails or its v2steps differs from its `work`. The leaves
//   are processed in batches of BATCH, so the memory is bounded independently of the input size
//   (a bad input line stops the run with exit status 2, after the lines of the earlier batches).
// Modes x7 and x7cost (checker 5, Collatz/LSA/V5.lean): the same search and the same needed
//   entries (with the same H), written as the version 5 certificate stream. One line per leaf:
//     C r m v2steps v3steps scan ent proc nodes bits | 0x<stream>      (x7)
//     C r m v2steps v3steps scan ent proc nodes bits                   (x7cost)
//   where ent counts the frontier entries read (one or two bits each), proc the processed ones,
//   nodes the chain nodes read (two bits each; a closing entry counts one), and bits the length
//   of the stream (`0x0` if empty). The version 5 frontier of a class holds only its needed
//   entries, in the order the check conses them: at every edge, per entry of the frontier, `0`
//   skip, `10` end of the edge, `11` process (a closing entry ends the edge; else per chain node
//   two bits: take its odd child, continue); a cover tree node is `1` followed by its three edges,
//   each followed by the tree of the child if it is open. scripts/gen_al.py --checker 5 reads
//   these lines (--cert from x7, --costs from x7cost). The modes without x7 print exactly what
//   they printed before the x7 modes were added.
// Residues are kept modulo 3^74 (decisions only need x mod 9 and one trit is lost per level).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef unsigned long long u64;
static int P, Q, H, X7;
static u128 MOD;
#define FUEL 64
typedef struct { u128 x, p; int d; } Ent;
static const int I0[9] = {0, 1, 0, 0, 1, 2, 0, 3, 0};

// one edge: entries of f (list order) extended with digit j and band T.
// g: children in list order (the kernel conses, so reversed generation order), par: parent index.
// cost[i]: kernel work of entry i (as mirror.py: chain nodes + 1, a closer without the +1).
// closers: indices of entries whose chain closes.
typedef struct { Ent *g; int *par; int *ci; int gn; int *cost; int *cl; int ncl; } Edge;

static void edge(Ent *f, int n, int j, int T, Edge *e) {
  int cap = 16, gn = 0;
  Ent *g = malloc(sizeof(Ent) * cap); int *par = malloc(sizeof(int) * cap);
  int *ci = malloc(sizeof(int) * cap);
  e->cost = malloc(sizeof(int) * (n ? n : 1)); e->cl = malloc(sizeof(int) * (n ? n : 1)); e->ncl = 0;
  for (int i = 0; i < n; i++) {
    u128 y = (f[i].x + (u128)3 * j * f[i].p) % MOD, p = f[i].p;
    int i0 = I0[(int)(y % 9)];
    y = (y << i0) % MOD; p = (p << i0) % MOD; int d = f[i].d + i0 * P;
    int c = 0, closed = 0;
    for (int it = 0; it < FUEL; it++) {
      c++;
      int r = (int)(y % 9);
      if (r != 2 && r != 8) break;
      if (d + P <= Q) { closed = 1; break; }
      if (d + P > Q + T) break;
      if (gn == cap) { cap *= 2; g = realloc(g, sizeof(Ent) * cap); par = realloc(par, sizeof(int) * cap);
        ci = realloc(ci, sizeof(int) * cap); }
      g[gn].x = (2 * y - 1) / 3; g[gn].p = (2 * p) % MOD; g[gn].d = d + P - Q; par[gn] = i; ci[gn] = it; gn++;
      int gg = r == 2 ? 2 : 4;
      y = (y << gg) % MOD; p = (p << gg) % MOD; d += gg * P;
    }
    if (closed) e->cl[e->ncl++] = i; else c++;
    e->cost[i] = c;
  }
  // list order: reverse generation order
  for (int a = 0, b = gn - 1; a < b; a++, b--) {
    Ent t = g[a]; g[a] = g[b]; g[b] = t; int u = par[a]; par[a] = par[b]; par[b] = u;
    u = ci[a]; ci[a] = ci[b]; ci[b] = u;
  }
  e->g = g; e->par = par; e->ci = ci; e->gn = gn;
}
static void edge_free(Edge *e) { free(e->g); free(e->par); free(e->ci); free(e->cost); free(e->cl); }

// v2 work of an edge: entries up to the first closer (which stops the search)
static u64 v2cost(Edge *e, int n) {
  u64 s = 0;
  int stop = e->ncl ? e->cl[0] : n - 1;
  for (int i = 0; i <= stop && i < n; i++) s += e->cost[i];
  return s;
}

typedef struct { u64 v2, v3, scan, edges, kept, ent, bits; int fail; } St;

// a growable string
typedef struct { char *s; size_t n, cap; } Buf;
static void bput(Buf *b, const char *t) {
  if (!b) return;
  size_t l = strlen(t);
  if (b->n + l + 1 > b->cap) { b->cap = 2 * (b->n + l + 1); b->s = realloc(b->s, b->cap); }
  memcpy(b->s + b->n, t, l + 1); b->n += l;
}
// the hex mask of the positions pos[0..k-1] (strictly increasing)
static void bmask(Buf *b, int *pos, int k) {
  if (!b) return;
  if (!k) { bput(b, " 0"); return; }
  int top = pos[k - 1], nn = top / 4 + 1;
  char *h = malloc(nn + 4); h[0] = ' '; h[1] = '0'; h[2] = 'x';
  for (int q = 0; q < nn; q++) h[3 + q] = 0;
  for (int a = 0; a < k; a++) h[3 + (nn - 1 - pos[a] / 4)] |= 1 << (pos[a] % 4);
  for (int q = 0; q < nn; q++) h[3 + q] = "0123456789abcdef"[(int)h[3 + q]];
  h[3 + nn] = 0; bput(b, h); free(h);
}

// cert tree node (built bottom-up, masks in v2 indices of the node's full frontier)
// For the version 5 stream (mode x7) also, per edge, in indices of the full frontiers (not
// remapped): the closing entry xcl (-1 if open) and the needed entries of the open child (index
// in the child's full frontier, parent index, chain index), in increasing child index.
typedef struct CN { int ne; int j[3]; int *k[3]; int nk[3]; struct CN *c[3]; u64 cost[3];
  int n; int xcl[3]; int xn[3]; int *xq[3], *xpar[3], *xci[3]; } CN;

// v2 indices in increasing order: needed[] flags of length n
// solve the node with full frontier f (n entries). js: remaining descent digits (or NULL), ts:
// bands from this level. Returns the CN and fills need[] (flags over f) with the union of kept sets.
static CN *solve(Ent *f, int n, const int *js, int njs, const int *ts, int nts, char *need, St *s) {
  CN *c = calloc(1, sizeof(CN));
  c->n = n; c->xcl[0] = c->xcl[1] = c->xcl[2] = -1;
  if (nts == 0 || (njs == 0 && n == 0)) { s->fail = 1; return c; }
  int T = ts[0];
  int nej = njs ? 1 : 3;
  c->ne = nej;
  int clch[3] = {-1, -1, -1}; Edge E[3]; int closedj[3] = {0, 0, 0};
  for (int a = 0; a < nej; a++) {
    int j = njs ? js[0] : a;
    c->j[a] = j;
    edge(f, n, j, T, &E[a]);
    s->v2 += v2cost(&E[a], n);
    s->ent += n;
    if (E[a].ncl) { closedj[a] = 1; continue; }
    // open child
    char *nd = calloc(E[a].gn + 1, 1);
    c->c[a] = solve(E[a].g, E[a].gn, njs ? js + 1 : NULL, njs ? njs - 1 : 0, ts + 1, nts - 1, nd, s);
    // kept set = parents of the needed entries of the child
    char *kp = calloc(n + 1, 1);
    for (int q = 0; q < E[a].gn; q++) if (nd[q]) kp[E[a].par[q]] = 1;
    if (X7) {
      int xn = 0; for (int q = 0; q < E[a].gn; q++) xn += nd[q];
      c->xq[a] = malloc(sizeof(int) * (xn + 1)); c->xpar[a] = malloc(sizeof(int) * (xn + 1));
      c->xci[a] = malloc(sizeof(int) * (xn + 1)); c->xn[a] = 0;
      for (int q = 0; q < E[a].gn; q++) if (nd[q]) {
        c->xq[a][c->xn[a]] = q; c->xpar[a][c->xn[a]] = E[a].par[q]; c->xci[a][c->xn[a]++] = E[a].ci[q]; }
    }
    // the child's masks are over its V3 frontier = children of kept parents: convert
    int *posmap = malloc(sizeof(int) * (E[a].gn + 1)); int np = 0;
    for (int q = 0; q < E[a].gn; q++) posmap[q] = kp[E[a].par[q]] ? np++ : -1;
    CN *ch = c->c[a];
    for (int b = 0; b < ch->ne; b++)
      for (int q = 0; q < ch->nk[b]; q++) ch->k[b][q] = posmap[ch->k[b][q]];
    free(posmap); free(nd);
    int k = 0; for (int i = 0; i < n; i++) k += kp[i];
    c->k[a] = malloc(sizeof(int) * (k + 1)); c->nk[a] = 0;
    for (int i = 0; i < n; i++) if (kp[i]) { c->k[a][c->nk[a]++] = i; need[i] = 1; }
    free(kp);
  }
  // closers
  for (int a = 0; a < nej; a++) {
    if (!closedj[a]) continue;
    int pick = E[a].cl[0];
    if (H == 2) for (int q = 0; q < E[a].ncl; q++) if (need[E[a].cl[q]]) { pick = E[a].cl[q]; break; }
    clch[a] = pick;
  }
  if (H == 2) { // a closer shared with another closed sibling
    for (int a = 0; a < nej; a++) {
      if (!closedj[a] || need[clch[a]]) continue;
      for (int b = 0; b < nej; b++) if (b != a && closedj[b])
        for (int q = 0; q < E[a].ncl; q++) if (E[a].cl[q] == clch[b]) { clch[a] = clch[b]; goto done; }
      done:;
    }
  }
  for (int a = 0; a < nej; a++) {
    if (!closedj[a]) continue;
    c->k[a] = malloc(sizeof(int)); c->k[a][0] = clch[a]; c->nk[a] = 1; need[clch[a]] = 1;
    c->xcl[a] = clch[a];
  }
  for (int a = 0; a < nej; a++) {
    u64 w = 0;
    for (int q = 0; q < c->nk[a]; q++) w += E[a].cost[c->k[a][q]];
    c->cost[a] = w;
    edge_free(&E[a]);
  }
  return c;
}

// after the positions are final: costs, scan and output
static void emit(CN *c, Buf *b, int path, St *s) {
  if (path) {
    // descent: masks in order, then the cover tree
    CN *x = c;
    while (x && x->ne == 1) {
      bmask(b, x->k[0], x->nk[0]);
      s->v3 += x->cost[0]; s->edges++; s->kept += x->nk[0];
      s->scan += x->nk[0] ? x->k[0][x->nk[0] - 1] + 1 : 0;
      s->bits += x->nk[0] ? x->k[0][x->nk[0] - 1] + 1 : 0;
      x = x->c[0];
    }
    bput(b, " |");
    if (x) emit(x, b, 0, s);
    return;
  }
  bput(b, " N");
  for (int a = 0; a < 3; a++) {
    bmask(b, c->k[a], c->nk[a]);
    s->v3 += c->cost[a]; s->edges++; s->kept += c->nk[a];
    s->scan += c->nk[a] ? c->k[a][c->nk[a] - 1] + 1 : 0;
    s->bits += c->nk[a] ? c->k[a][c->nk[a] - 1] + 1 : 0;
    if (c->c[a]) emit(c->c[a], b, 0, s); else bput(b, " L");
  }
}
static void cn_free(CN *c) {
  if (!c) return;
  for (int a = 0; a < 3; a++) {
    free(c->k[a]); free(c->xq[a]); free(c->xpar[a]); free(c->xci[a]); cn_free(c->c[a]); }
  free(c);
}

// ---- version 5 (Collatz/LSA/V5.lean, modes x7 and x7cost): the certificate as one bit stream.
// The frontier of a class in version 5 ("X7 frontier") holds only its needed entries, in the
// order the check conses them; it is given as indices into the class's full frontier.
typedef struct { u64 *w; size_t n, cap; } Bits;  // n bits, least significant first
static void xput(Bits *b, int bit) {
  if (b->n / 64 >= b->cap) {
    size_t c = b->cap ? 2 * b->cap : 64;
    b->w = realloc(b->w, c * 8); memset(b->w + b->cap, 0, (c - b->cap) * 8); b->cap = c; }
  if (bit) b->w[b->n / 64] |= 1ULL << (b->n % 64);
  b->n++;
}
// ent: entries read (one or two bits each), proc: entries processed, nodes: chain nodes read
// (two bits each; a closing entry counts one), kids: odd children taken
typedef struct { u64 ent, proc, nodes, kids; } XSt;
typedef struct { long key; int q; } KQ;
static int kqcmp(const void *a, const void *b) {
  long x = ((const KQ *)a)->key, y = ((const KQ *)b)->key; return x < y ? -1 : x > y; }

// the bits of edge a of the node c whose X7 frontier is f5 (nf5 entries); for an open child its
// X7 frontier (malloc'd) in *cf, *ncf
static void x7edge(CN *c, int a, const int *f5, int nf5, Bits *b, XSt *st, int **cf, int *ncf) {
  *cf = NULL; *ncf = 0;
  if (c->xcl[a] >= 0) {  // skip up to the closing entry, process it (the edge ends there)
    for (int p = 0; p < nf5; p++) {
      st->ent++;
      if (f5[p] == c->xcl[a]) { xput(b, 1); xput(b, 1); st->proc++; st->nodes++; return; }
      xput(b, 0);
    }
    fprintf(stderr, "x7: the closing entry is not in the frontier\n"); exit(3);
  }
  int n = c->n, xn = c->xn[a];
  u64 *cm = calloc(n + 1, 8);  // per entry of the full frontier: chain indices of needed children
  int *pos5 = malloc(sizeof(int) * (n + 1));
  for (int i = 0; i < n; i++) pos5[i] = -1;
  for (int p = 0; p < nf5; p++) pos5[f5[p]] = p;
  KQ *kq = malloc(sizeof(KQ) * (xn + 1));
  for (int t = 0; t < xn; t++) {
    int par = c->xpar[a][t], ci = c->xci[a][t];
    if (pos5[par] < 0 || ci < 0 || ci >= 64) {
      fprintf(stderr, "x7: a needed entry has no parent in the frontier\n"); exit(3); }
    cm[par] |= 1ULL << ci;
    kq[t].key = (long)pos5[par] * 64 + ci; kq[t].q = c->xq[a][t];
  }
  int last = -1;
  for (int p = 0; p < nf5; p++) if (cm[f5[p]]) last = p;
  for (int p = 0; p <= last; p++) {
    st->ent++;
    u64 m = cm[f5[p]];
    if (!m) { xput(b, 0); continue; }
    xput(b, 1); xput(b, 1); st->proc++;
    int hi = 63 - __builtin_clzll(m);
    for (int i = 0; i <= hi; i++) { xput(b, (m >> i) & 1); xput(b, i < hi); st->nodes++; }
    st->kids += __builtin_popcountll(m);
  }
  if (last + 1 < nf5) { xput(b, 1); xput(b, 0); st->ent++; }  // end of the edge
  // the child's X7 frontier: taken in frontier order, chain index ascending, consed (reversed)
  qsort(kq, xn, sizeof(KQ), kqcmp);
  int *o = malloc(sizeof(int) * (xn + 1));
  for (int t = 0; t < xn; t++) o[xn - 1 - t] = kq[t].q;
  *cf = o; *ncf = xn;
  free(cm); free(pos5); free(kq);
}
// a cover tree node: the bit 1, then per child its edge and (if open) its tree
static void x7node(CN *c, const int *f5, int nf5, Bits *b, XSt *st) {
  xput(b, 1);
  for (int a = 0; a < 3; a++) {
    int *cf, ncf;
    x7edge(c, a, f5, nf5, b, st, &cf, &ncf);
    if (c->xcl[a] < 0) {
      if (!c->c[a]) { fprintf(stderr, "x7: an open child without a tree\n"); exit(3); }
      x7node(c->c[a], cf, ncf, b, st);
    }
    free(cf);
  }
}
// a leaf: the descent edges (a closed one ends the check), then the cover tree
static void x7leaf(CN *c, Bits *b, XSt *st) {
  int root = 0, *own = NULL; const int *f5 = &root; int nf5 = 1;
  CN *x = c;
  while (x && x->ne == 1) {
    int *cf, ncf;
    x7edge(x, 0, f5, nf5, b, st, &cf, &ncf);
    free(own);
    if (x->xcl[0] >= 0) return;
    own = cf; f5 = cf; nf5 = ncf; x = x->c[0];
  }
  if (x) x7node(x, f5, nf5, b, st);
  free(own);
}
// the stream as a hexadecimal number
static void x7hex(Bits *b, Buf *o) {
  size_t nw = (b->n + 63) / 64;
  while (nw > 0 && b->w[nw - 1] == 0) nw--;
  if (nw == 0) { bput(o, " 0x0"); return; }
  char t[24];
  snprintf(t, sizeof t, " 0x%llx", (unsigned long long)b->w[nw - 1]); bput(o, t);
  for (size_t i = nw - 1; i-- > 0;) { snprintf(t, sizeof t, "%016llx", (unsigned long long)b->w[i]); bput(o, t); }
}

typedef struct { u64 r; int m; u64 work; int ts[64]; int nts; } Leaf;

// leaves are read and processed in batches of BATCH (in parallel within a batch, printed in input
// order), so the memory does not grow with the input
#define BATCH 65536
int main(int argc, char **argv) {
  if (argc < 4 || argc > 5 ||
      (argc == 5 && strcmp(argv[4], "cost") && strcmp(argv[4], "x7") && strcmp(argv[4], "x7cost")) ||
      (atoi(argv[3]) != 1 && atoi(argv[3]) != 2)) {
    fprintf(stderr, "usage: al_cert P Q H [cost|x7|x7cost] < leaves   (H = 1 or 2)\n"); return 2; }
  P = atoi(argv[1]); Q = atoi(argv[2]); H = atoi(argv[3]);
  X7 = argc == 5 && argv[4][0] == 'x';
  int costonly = argc == 5 && !X7, x7cost = X7 && argv[4][2] == 'c';
  MOD = 1; for (int i = 0; i < 74; i++) MOD *= 3;
  Leaf *L = malloc(sizeof(Leaf) * BATCH);
  char **out = calloc(BATCH, sizeof(char *));
  char *line = NULL; size_t ll = 0;
  St tot = {0}; u64 nfail = 0, nmis = 0, ntot = 0; XSt xtot = {0}; u64 xbits = 0;
  int eof = 0;
  while (!eof) {
    int nl = 0;
    while (nl < BATCH) {
      if (getline(&line, &ll, stdin) <= 0) { eof = 1; break; }
      if (line[0] != 'L' || line[1] != ' ') continue;
      Leaf *x = &L[nl]; int ok, off;
      if (sscanf(line + 2, "%llu %d %d %llu %n", &x->r, &x->m, &ok, &x->work, &off) < 4 || ok != 1) {
        fprintf(stderr, "bad leaf line: %s", line); return 2; }
      // digits and bands are kept in fixed arrays of 64 (= FUEL); r < 2^64 has at most 41 digits
      if (x->m < 1 || x->m > 41) { fprintf(stderr, "leaf depth out of range: %s", line); return 2; }
      char *t = line + 2 + off; x->nts = 0;
      while (*t && *t != '\n') {
        if (x->nts == 64) { fprintf(stderr, "more than 64 bands: %s", line); return 2; }
        x->ts[x->nts++] = (int)strtol(t, &t, 10); if (*t == ',') t++; }
      while (x->nts > 1 && x->ts[x->nts - 1] == 0 && x->ts[x->nts - 2] == 0) x->nts--;
      nl++;
    }
    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < nl; i++) {
      Leaf *x = &L[i];
      int ds[64]; u64 r = x->r;
      for (int q = 0; q < x->m; q++) { ds[q] = r % 3; r /= 3; }
      St s = {0};
      Ent root = {ds[0], 1, 0};
      char need = 0;
      CN *c;
      if (x->m == 1) c = solve(&root, 1, NULL, 0, x->ts, x->nts, &need, &s);
      else c = solve(&root, 1, ds + 1, x->m - 1, x->ts, x->nts, &need, &s);
      Buf b = {0}, *bp = costonly || X7 ? NULL : &b;
      char hd[128]; bput(&b, "");
      St s2 = {0};
      if (x->m == 1) { bput(bp, " |"); emit(c, bp, 0, &s2); } else emit(c, bp, 1, &s2);
      snprintf(hd, sizeof hd, costonly ? "C %llu %d %llu %llu %llu" : "C %llu %d %llu %llu %llu |",
               x->r, x->m, s.v2, s2.v3, s2.scan);
      if (costonly) b.n = 0;
      XSt xs = {0}; Bits xb = {0};
      if (X7) {  // heads `C r m v2 v3 scan ent proc nodes bits`, then (mode x7) `| 0x<stream>`
        if (!s.fail) x7leaf(c, &xb, &xs);
        snprintf(hd, sizeof hd, "C %llu %d %llu %llu %llu %llu %llu %llu %llu", x->r, x->m, s.v2,
                 s2.v3, s2.scan, xs.ent, xs.proc, xs.nodes, (u64)xb.n);
        bput(&b, "");
        b.n = 0; b.s[0] = 0;
        if (!x7cost) { bput(&b, " |"); x7hex(&xb, &b); }
        free(xb.w);
      }
      size_t hl = strlen(hd);
      out[i] = malloc(hl + b.n + 2); memcpy(out[i], hd, hl); memcpy(out[i] + hl, b.s, b.n); out[i][hl + b.n] = 0;
      free(b.s); cn_free(c);
      #pragma omp critical
      {
        tot.v2 += s.v2; tot.v3 += s2.v3; tot.scan += s2.scan; tot.edges += s2.edges; tot.kept += s2.kept;
        tot.ent += s.ent; tot.bits += s2.bits;
        nfail += s.fail; nmis += s.v2 != x->work;
        xtot.ent += xs.ent; xtot.proc += xs.proc; xtot.nodes += xs.nodes; xtot.kids += xs.kids; xbits += xb.n;
      }
    }
    for (int i = 0; i < nl; i++) { puts(out[i]); free(out[i]); }
    ntot += nl;
  }
  fprintf(stderr, "leaves=%llu v2=%llu v3=%llu (%.4f) scan=%llu edges=%llu kept=%llu ent=%llu maskbits=%llu fail=%llu work_mismatch=%llu\n",
          ntot, tot.v2, tot.v3, (double)tot.v3 / tot.v2, tot.scan, tot.edges, tot.kept, tot.ent, tot.bits, nfail, nmis);
  if (X7)
    fprintf(stderr, "x7: ent=%llu proc=%llu nodes=%llu kids=%llu bits=%llu\n",
            xtot.ent, xtot.proc, xtot.nodes, xtot.kids, xbits);
  return nfail || nmis ? 1 : 0;
}
