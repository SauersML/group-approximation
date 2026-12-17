/* Exact count of self-avoiding polygons on Z^d, and of cycles of length L through one fixed edge, for all d.
   For d = 2..6 and even L <= 12: N(L,d) = number of self-avoiding walks with L-1 steps from 0 to e_1 (edge {0,e_1} itself not used, automatic for L >= 4).
   Polygons per site p(L,d) = N(L,d) d / L. A polygon of length L uses at most L/2 dimensions, so p(L,d) = sum_{k=2}^{L/2} c(L,k) binom(d,k).
   Known values to compare: p(4..10,3) = 3, 22, 207, 2412. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#define LM 12
typedef unsigned long long u64;
static int dist1(const int *x, int d) { int s = abs(x[0]-1); for (int i = 1; i < d; i++) s += abs(x[i]); return s; }
/* depth-first; visited positions kept in a list (at most 12 long) as packed codes */
static u64 dfs(int d, int *x, long code, long *seen, int n, int left, const long *w) {
  if (left == 0) return dist1(x, d) == 0;
  if (dist1(x, d) > left) return 0;
  if (dist1(x, d) == 0) return 0;
  u64 c = 0;
  for (int i = 0; i < d; i++) for (int s = -1; s <= 1; s += 2) {
    long nc = code + s*w[i]; int bad = 0;
    for (int t = 0; t < n; t++) if (seen[t] == nc) { bad = 1; break; }
    if (bad) continue;
    x[i] += s; seen[n] = nc; c += dfs(d, x, nc, seen, n+1, left-1, w); x[i] -= s;
  }
  return c;
}
int main(void) {
  static double p[LM+1][8]; long w[8]; w[0] = 1; for (int i = 1; i < 8; i++) w[i] = w[i-1]*32;
  printf("L d N(L,d) polygons_per_site\n");
  for (int L = 4; L <= LM; L += 2) for (int d = 2; d <= L/2 && d <= 6; d++) {
    u64 tot = 0; int S = 2*d;
    /* first two steps give the parallel jobs */
    #pragma omp parallel for schedule(dynamic,1) reduction(+:tot)
    for (int job = 0; job < S*S; job++) {
      int a = job/S, b = job%S, x[8] = {0}; long seen[LM+2], code = 1L<<40; int n = 0; seen[n++] = code;
      int st[2] = {a, b}, ok = 1;
      for (int q = 0; q < 2 && ok; q++) { int i = st[q]/2, s = st[q]%2 ? 1 : -1; x[i] += s; code += s*w[i];
        for (int t = 0; t < n; t++) if (seen[t] == code) ok = 0;
        if (dist1(x, d) == 0) ok = 0; seen[n++] = code; }
      if (ok) tot += dfs(d, x, code, seen, n, L-3, w);
    }
    p[L][d] = (double)tot*d/L; printf("%d %d %llu %.6f\n", L, d, tot, p[L][d]); fflush(stdout);
  }
  printf("\ncoefficients c(L,k)\n");
  static double c[LM+1][8];
  for (int L = 4; L <= LM; L += 2) { printf("L=%d:", L);
    for (int k = 2; k <= L/2; k++) { double v = p[L][k]; double bin;
      for (int m = 2; m < k; m++) { bin = 1; for (int t = 0; t < m; t++) bin = bin*(k-t)/(t+1); v -= c[L][m]*bin; }
      c[L][k] = v; printf(" %.6f", v); }
    printf("\n"); }
  printf("\nN(L,d) for d = 7..12\n");
  for (int d = 7; d <= 12; d++) { printf("d=%d:", d);
    for (int L = 4; L <= LM; L += 2) { double s = 0; for (int k = 2; k <= L/2; k++) { double bin = 1; for (int t = 0; t < k; t++) bin = bin*(d-t)/(t+1); s += c[L][k]*bin; }
      printf(" %.6f", s*L/d); }
    printf("\n"); }
  return 0;
}
