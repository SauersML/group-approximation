/* Annealing: N = w*w cells in the square grid; every w x w window holds at most m of them.
   Least half-perimeter p found, against w*min(c+1/c, 2 S(c)), c = m/N (S: as many squares of area c as fit, and one rest).
   A value below the bound would be a counterexample. args: w seconds seed mlo mhi */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define G 48
static unsigned long long s0;
static inline unsigned rnd(void){ s0 ^= s0 << 13; s0 ^= s0 >> 7; s0 ^= s0 << 17; return (unsigned)(s0 >> 16); }
static double ru(void){ return rnd() / 4294967296.0; }
static char a[G][G], best[G][G]; static int cnt[G][G], w, N, m, px[4096], py[4096];
static int nb(int x, int y){ return a[(x+1)%G][y] + a[(x+G-1)%G][y] + a[x][(y+1)%G] + a[x][(y+G-1)%G]; }
static int upd(int x, int y, int d){ /* change of sum of (cnt-m)^+ */
  int r = 0; for (int i = 0; i < w; i++) { int u = x - i; if (u < 0) u += G;
    for (int j = 0; j < w; j++) { int v = y - j; if (v < 0) v += G; int c = cnt[u][v];
      if (d > 0) r += c >= m; else r -= c > m; cnt[u][v] = c + d; } } return r; }
int main(int c, char **v){
  w = atoi(v[1]); double sec = atof(v[2]); s0 = 88172645463325252ULL + 7919ULL * atoi(v[3]);
  int lo = atoi(v[4]), hi = atoi(v[5]); N = w * w; int runs = 6;
  for (m = lo; m <= hi; m++) {
    double C = (double)m / N, R = C + 1 / C; int n = (int)(1 / C + 1e-9); double S = 2 * (n * sqrt(C) + sqrt(fmax(0, 1 - n * C)));
    double B = w * fmin(R, S); int bp = 1 << 30;
    for (int run = 0; run < runs; run++) {
      memset(a, 0, sizeof a); memset(cnt, 0, sizeof cnt); int pen = 0, adj = 0, k = 0;
      int L = w * (1 + run % 4); if (L > G) L = G;
      for (int i = 0; k < N; i++) { int x = 4 + i % L, y = 4 + i / L; if (x >= G) x -= G; a[x][y] = 1; px[k] = x; py[k++] = y; pen += upd(x, y, 1); }
      for (int i = 0; i < N; i++) adj += nb(px[i], py[i]); adj /= 2;
      double T0 = 2.0, T1 = 0.12; clock_t t0 = clock(); double lim = sec / ((hi - lo + 1) * runs), T = T0; double lam = 0.15;
      for (long it = 0;; it++) {
        if (!(it & 1023)) { double f = (double)(clock() - t0) / CLOCKS_PER_SEC / lim; if (f > 1) break; T = T0 * pow(T1 / T0, f); lam = 0.05 + 0.6 * f; }
        int i = rnd() % N, x = px[i], y = py[i], q = rnd() % N, X, Y;
        if (rnd() % 50) { int d = rnd() & 3; X = (px[q] + (d == 0) - (d == 1) + G) % G; Y = (py[q] + (d == 2) - (d == 3) + G) % G; }
        else { X = rnd() % G; Y = rnd() % G; }
        if (a[X][Y]) continue;
        int o = nb(x, y); a[x][y] = 0; int e = nb(X, Y);
        int dp = upd(x, y, -1); dp += upd(X, Y, 1);
        double dE = -(e - o) + lam * dp;
        if (dE <= 0 || ru() < exp(-dE / T)) { a[X][Y] = 1; px[i] = X; py[i] = Y; adj += e - o; pen += dp;
          if (pen == 0 && 2 * N - adj < bp) { bp = 2 * N - adj; memcpy(best, a, sizeof a); } }
        else { upd(X, Y, -1); upd(x, y, 1); a[x][y] = 1; } } }
    printf("w=%d m=%d c=%.4f p=%d bound=%.3f (strip %.3f, squares %.3f) %s\n", w, m, C, bp, B, w * R, w * S, bp < B - 1e-9 ? "BELOW" : "ok");
    if (bp < B - 1e-9) for (int y = 0; y < G; y++) { int z = 0; for (int x = 0; x < G; x++) z += best[x][y]; if (z) { for (int x = 0; x < G; x++) putchar(best[x][y] ? '#' : '.'); putchar('\n'); } }
    fflush(stdout); }
  return 0; }
