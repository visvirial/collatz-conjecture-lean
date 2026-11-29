// al_cert.c: certificates for the version 3 kernel check (Collatz/LSA/V3.lean).
//
// gcc -O2 -fopenmp -o al_cert scripts/al_cert.c
// ./al_cert P Q H [cost] < leaves   (H = closer heuristic, 1 or 2; al.yml uses 2)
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
//   of threads). Exit status 1 if a leaf fails or its v2steps differs from its `work`.
// Residues are kept modulo 3^74 (decisions only need x mod 9 and one trit is lost per level).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef unsigned long long u64;
static int P, Q, H;
static u128 MOD;
#define FUEL 64
typedef struct { u128 x, p; int d; } Ent;
static const int I0[9] = {0, 1, 0, 0, 1, 2, 0, 3, 0};

// one edge: entries of f (list order) extended with digit j and band T.
// g: children in list order (the kernel conses, so reversed generation order), par: parent index.
// cost[i]: kernel work of entry i (as mirror.py: chain nodes + 1, a closer without the +1).
// closers: indices of entries whose chain closes.
typedef struct { Ent *g; int *par; int gn; int *cost; int *cl; int ncl; } Edge;

static void edge(Ent *f, int n, int j, int T, Edge *e) {
  int cap = 16, gn = 0;
  Ent *g = malloc(sizeof(Ent) * cap); int *par = malloc(sizeof(int) * cap);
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
      if (gn == cap) { cap *= 2; g = realloc(g, sizeof(Ent) * cap); par = realloc(par, sizeof(int) * cap); }
      g[gn].x = (2 * y - 1) / 3; g[gn].p = (2 * p) % MOD; g[gn].d = d + P - Q; par[gn] = i; gn++;
      int gg = r == 2 ? 2 : 4;
      y = (y << gg) % MOD; p = (p << gg) % MOD; d += gg * P;
    }
    if (closed) e->cl[e->ncl++] = i; else c++;
    e->cost[i] = c;
  }
  // list order: reverse generation order
  for (int a = 0, b = gn - 1; a < b; a++, b--) {
    Ent t = g[a]; g[a] = g[b]; g[b] = t; int u = par[a]; par[a] = par[b]; par[b] = u;
  }
  e->g = g; e->par = par; e->gn = gn;
}
static void edge_free(Edge *e) { free(e->g); free(e->par); free(e->cost); free(e->cl); }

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
typedef struct CN { int ne; int j[3]; int *k[3]; int nk[3]; struct CN *c[3]; u64 cost[3]; } CN;

// v2 indices in increasing order: needed[] flags of length n
// solve the node with full frontier f (n entries). js: remaining descent digits (or NULL), ts:
// bands from this level. Returns the CN and fills need[] (flags over f) with the union of kept sets.
static CN *solve(Ent *f, int n, const int *js, int njs, const int *ts, int nts, char *need, St *s) {
  CN *c = calloc(1, sizeof(CN));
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
  for (int a = 0; a < 3; a++) { free(c->k[a]); cn_free(c->c[a]); }
  free(c);
}

typedef struct { u64 r; int m; u64 work; int ts[64]; int nts; } Leaf;

int main(int argc, char **argv) {
  if (argc < 4 || argc > 5 || (argc == 5 && strcmp(argv[4], "cost")) ||
      (atoi(argv[3]) != 1 && atoi(argv[3]) != 2)) {
    fprintf(stderr, "usage: al_cert P Q H [cost] < leaves   (H = 1 or 2)\n"); return 2; }
  P = atoi(argv[1]); Q = atoi(argv[2]); H = atoi(argv[3]);
  int costonly = argc == 5;
  MOD = 1; for (int i = 0; i < 74; i++) MOD *= 3;
  int nl = 0, cap = 1024; Leaf *L = malloc(sizeof(Leaf) * cap);
  char *line = NULL; size_t ll = 0;
  while (getline(&line, &ll, stdin) > 0) {
    if (line[0] != 'L' || line[1] != ' ') continue;
    if (nl == cap) { cap *= 2; L = realloc(L, sizeof(Leaf) * cap); }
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
  char **out = calloc(nl, sizeof(char *));
  St tot = {0}; u64 nfail = 0, nmis = 0;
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
    Buf b = {0}, *bp = costonly ? NULL : &b;
    char hd[128]; bput(&b, "");
    St s2 = {0};
    if (x->m == 1) { bput(bp, " |"); emit(c, bp, 0, &s2); } else emit(c, bp, 1, &s2);
    snprintf(hd, sizeof hd, costonly ? "C %llu %d %llu %llu %llu" : "C %llu %d %llu %llu %llu |",
             x->r, x->m, s.v2, s2.v3, s2.scan);
    if (costonly) b.n = 0;
    size_t hl = strlen(hd);
    out[i] = malloc(hl + b.n + 2); memcpy(out[i], hd, hl); memcpy(out[i] + hl, b.s, b.n); out[i][hl + b.n] = 0;
    free(b.s); cn_free(c);
    #pragma omp critical
    {
      tot.v2 += s.v2; tot.v3 += s2.v3; tot.scan += s2.scan; tot.edges += s2.edges; tot.kept += s2.kept;
      tot.ent += s.ent; tot.bits += s2.bits;
      nfail += s.fail; nmis += s.v2 != x->work;
    }
  }
  for (int i = 0; i < nl; i++) { puts(out[i]); free(out[i]); }
  fprintf(stderr, "leaves=%d v2=%llu v3=%llu (%.4f) scan=%llu edges=%llu kept=%llu ent=%llu maskbits=%llu fail=%llu work_mismatch=%llu\n",
          nl, tot.v2, tot.v3, (double)tot.v3 / tot.v2, tot.scan, tot.edges, tot.kept, tot.ent, tot.bits, nfail, nmis);
  return nfail || nmis ? 1 : 0;
}
