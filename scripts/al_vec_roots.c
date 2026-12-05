// al_vec_roots.c: al_vec's TREE mode restricted to listed task roots (the reference for al_gpu ONLY=).
// gcc -O2 -fopenmp -o al_vec_roots scripts/al_vec_roots.c
// TREE="W0 mmax" ./al_vec_roots P Q D split Lmax Tbig < roots   (one root r mod 3^split per line)
// Prints the S/L lines of tree(r, split) for each listed root (al_vec's own code) and a `# done`
// line with the tasks of the run and the totals of the listed roots (as al_gpu with ONLY=).
// NTK=n gives the number of tasks of the `# done` line instead of al_vec's serial top().
#define main al_vec_main
#include "al_vec.c"
#undef main
int main(int argc, char **argv) {
  pruneInit();
  P = atoi(argv[1]); Q = atoi(argv[2]); D = atoi(argv[3]); split = atoi(argv[4]); Lmax = atoi(argv[5]);
  Tbig = atoi(argv[6]); pruneTab(Tbig);
  sscanf(getenv("TREE"), "%llu %d", &W0, &mmax);
  P3[0] = 1; for (int i = 1; i <= 40; i++) P3[i] = P3[i - 1] * 3;
  Ad tot = {0}; double t0 = omp_get_wtime();
  // NTK=n: the number of tasks for the `# done` line (al_vec's serial top() is slow for 1/2 at split 16)
  if (getenv("NTK")) ntk = atoi(getenv("NTK")); else { top(1, 1, 0, &tot); top(2, 1, 0, &tot); }
  static u64 rs[1 << 22]; int n = 0; unsigned long long v;
  while (n < (1 << 22) && scanf("%llu", &v) == 1) rs[n++] = v;
  #pragma omp parallel
  {
    Ad a = {0};
    #pragma omp for schedule(dynamic, 1)
    for (int i = 0; i < n; i++) tree(rs[i], split, &a);
    #pragma omp critical
    { tot.w1 += a.w1; tot.w2 += a.w2; tot.cw += a.cw; tot.chunks += a.chunks; tot.big += a.big; tot.fail += a.fail; }
  }
  printf("# done tasks=%d stage1=%llu kernel=%llu leaves=%llu overW0=%llu fail=%llu time=%.0fs\n",
         ntk, tot.w1, tot.w2, tot.chunks, tot.big, tot.fail, omp_get_wtime() - t0);
  return tot.fail ? 1 : 0;
}
