/* Annealing over connected sets in [0,2]^2 that meet every horizontal and vertical line in an interval:
   m columns with free widths, column i = [lo_i, hi_i], hi rises to a peak and falls, lo falls to a valley and rises,
   neighbouring columns overlap. The largest unit window w is exact (its area is linear in each direction between break points).
   Mode A: largest |E|/w with w < 1/2 (the theorem says at most 3).
   Mode B: least w - min(1,|E|/3) with |E| >= 3/2 (a negative value would answer the open question with no).
   args: seconds seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define M 12
typedef struct { double x[M + 1], lo[M], hi[M]; int p, q; } S;
static unsigned long long s0;
static double ru(void){ s0 ^= s0 << 13; s0 ^= s0 >> 7; s0 ^= s0 << 17; return (double)(s0 >> 12) / 4503599627370496.0; }
static double cl(double v, double a, double b){ return v < a ? a : v > b ? b : v; }
static int fix(S *e){
  for (int i = 1; i <= e->p; i++) if (e->hi[i] < e->hi[i-1]) e->hi[i] = e->hi[i-1];
  for (int i = M - 2; i >= e->p; i--) if (e->hi[i] < e->hi[i+1]) e->hi[i] = e->hi[i+1];
  for (int i = 1; i <= e->q; i++) if (e->lo[i] > e->lo[i-1]) e->lo[i] = e->lo[i-1];
  for (int i = M - 2; i >= e->q; i--) if (e->lo[i] > e->lo[i+1]) e->lo[i] = e->lo[i+1];
  for (int i = 0; i < M; i++) { if (e->hi[i] < e->lo[i] || e->x[i+1] < e->x[i]) return 0;
    if (i && (e->lo[i] > e->hi[i-1] || e->lo[i-1] > e->hi[i])) return 0; }
  return 1; }
static double area(const S *e){ double a = 0; for (int i = 0; i < M; i++) a += (e->x[i+1] - e->x[i]) * (e->hi[i] - e->lo[i]); return a; }
static double win(const S *e){
  double T[4 * M + 2], b = 0; int nt = 0; T[nt++] = 0; T[nt++] = 1;
  for (int i = 0; i < M; i++) for (int k = 0; k < 2; k++) { double v = k ? e->hi[i] : e->lo[i]; if (v >= 1) v -= 1; T[nt++] = v; }
  for (int g = 0; g <= M; g++) { double s = e->x[g]; if (s > 1) s -= 1; double w[M];
    for (int i = 0; i < M; i++) w[i] = fmax(0, fmin(e->x[i+1], s + 1) - fmax(e->x[i], s));
    for (int j = 0; j < nt; j++) { double t = T[j], a = 0; for (int i = 0; i < M; i++) if (w[i] > 0) { double d = fmin(e->hi[i], t + 1) - fmax(e->lo[i], t); if (d > 0) a += w[i] * d; } if (a > b) b = a; } }
  return b; }
static double en(const S *e, int mode, double *A, double *w){ *A = area(e); *w = win(e);
  if (*w < 1e-4) return 9;
  if (!mode) return -*A / *w + (*w >= 0.5 ? 20 * (*w - 0.5) + 0.01 : 0);
  return *w - fmin(1, *A / 3) + (*A < 1.5 ? 5 * (1.5 - *A) : 0); }
int main(int c, char **v){
  double sec = atof(v[1]); s0 = 88172645463325252ULL + 7919ULL * atoi(v[2]); long tot = 0;
  for (int mode = 0; mode < 2; mode++) { int runs = 12; double best = 9; S B; memset(&B, 0, sizeof B); int bad = 0;
    for (int r = 0; r < runs; r++) { S e; double A, w;
      for (int i = 0; i <= M; i++) e.x[i] = 2.0 * i / M;
      e.p = (int)(ru() * M); e.q = (int)(ru() * M);
      double h = 0.3 + 1.2 * ru(); for (int i = 0; i < M; i++) { e.lo[i] = 1 - h / 2; e.hi[i] = 1 + h / 2; }
      double E = en(&e, mode, &A, &w); clock_t t0 = clock(); double lim = sec / 2 / runs, T = 0.1, st = 0.3;
      for (long it = 0;; it++) { if (!(it & 255)) { double f = (double)(clock() - t0) / CLOCKS_PER_SEC / lim; if (f > 1) break; T = 0.1 * pow(1e-3, f); st = 0.4 * pow(0.02, f); }
        S n = e; int k = (int)(ru() * 10), i = (int)(ru() * M); double d = st * (2 * ru() - 1);
        if (k < 3) n.hi[i] = cl(n.hi[i] + d, 0, 2); else if (k < 6) n.lo[i] = cl(n.lo[i] + d, 0, 2);
        else if (k < 8) { if (i) n.x[i] = cl(n.x[i] + d, n.x[i-1], n.x[i+1]); }
        else if (k == 8) { if (ru() < 0.5) n.p = i; else n.q = i; }
        else { int j = (int)(ru() * M); if (ru() < 0.5) n.hi[i] = n.hi[j]; else n.lo[i] = n.lo[j]; if (ru() < 0.3) n.hi[i] = n.lo[i] = cl(n.hi[i], 0, 2); }
        if (!fix(&n)) continue;
        double A2, w2, E2 = en(&n, mode, &A2, &w2); tot++;
        if (!mode && w2 < 0.5 && w2 > 1e-4 && A2 > 3 * w2 + 1e-9) bad++;
        if (E2 <= E || ru() < exp((E - E2) / T)) { e = n; E = E2; if (E < best) { best = E; B = e; } } } }
    double A, w; en(&B, mode, &A, &w);
    printf("mode %c: best %.6f  area %.5f  largest window %.5f  ratio %.5f%s\n", 'A' + mode, best, A, w, A / w, mode ? "" : bad ? "  VIOLATED" : "  never above 3");
    for (int i = 0; i < M; i++) printf("  x %.3f-%.3f  y %.3f-%.3f\n", B.x[i], B.x[i+1], B.lo[i], B.hi[i]); }
  printf("sets tested %ld\n", tot); return 0; }
