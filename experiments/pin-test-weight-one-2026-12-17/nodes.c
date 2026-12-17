// nodes.c : random networks of two-in two-out crossings with arbitrary wiring; exact enumeration of all 2^L states.
// Crossing k: state 0 joins in-ports 2k -> out 2k and 2k+1 -> 2k+1, state 1 exchanges them (probability u_k, independent).
// Sources 0..s-1 lead to sinks sigma(i). Closed loops get weight theta (theta = 0: no loops allowed).
// Checks, for theta = 0 and theta = 1 (and 2, 3 as comparison):
//  (L2) Cov(h(sigma0), h(sigma1)) <= 0 for ALL real h: largest eigenvalue of the symmetrised covariance matrix must be <= 0.
//  (Lm) E prod_{i<m} h(sigma i) <= prod E h(sigma i) for h >= 0, m = 3: ratio must be <= 1.
//  (GN) some crossing k has D_0^k D_1^k <= 0, D_i^k = E[h(sigma i)|v_k=1] - E[h(sigma i)|v_k=0].   (F) already one of the two FIRST crossings does.
// Use: ./nodes L s seconds seed
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define ML 12
#define MS 6
static int L, s;
typedef struct { int to[2 * ML + MS]; double u[ML], h[MS]; } Net;   // to[out-port or 2L+source] = in-port or 2L+sink
static double P2[MS][MS], P1[3][MS], Z, E3, EY[3], cond[ML][2][3], zc[ML][2], ev2;
static double rnd(void) { return drand48(); }
static void run(const Net *N, double th) {
  memset(P2, 0, sizeof P2); memset(P1, 0, sizeof P1); memset(cond, 0, sizeof cond); memset(zc, 0, sizeof zc); Z = E3 = 0; EY[0] = EY[1] = EY[2] = 0;
  int W = 2 * L, tot = W + s;
  for (int c = 0; c < 1 << L; c++) {
    double w = 1; for (int k = 0; k < L; k++) w *= c >> k & 1 ? N->u[k] : 1 - N->u[k];
    if (w == 0) continue;
    int seen = 0, sig[MS];
    for (int i = 0; i < s; i++) { int x = N->to[W + i]; while (x < W) { seen |= 1 << x; x = N->to[x ^ (c >> (x >> 1) & 1)]; } sig[i] = x - W; }
    for (int x0 = 0; x0 < W; x0++) if (!(seen >> x0 & 1)) { w *= th; int x = x0; while (!(seen >> x & 1)) { seen |= 1 << x; x = N->to[x ^ (c >> (x >> 1) & 1)]; } }
    if (w == 0) continue;
    (void)tot; Z += w; P2[sig[0]][sig[1]] += w; double pr = 1;
    for (int i = 0; i < 3 && i < s; i++) { P1[i][sig[i]] += w; double y = N->h[sig[i]]; EY[i] += w * y; pr *= y; }
    E3 += w * pr;
    for (int k = 0; k < L; k++) { int v = c >> k & 1; zc[k][v] += w; for (int i = 0; i < 3 && i < s; i++) cond[k][v][i] += w * N->h[sig[i]]; }
  }
}
static double topeig(double A[MS][MS]) {   // Jacobi
  for (int it = 0; it < 60; it++) { double off = 0; int p = 0, q = 1; for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) if (fabs(A[i][j]) > off) { off = fabs(A[i][j]); p = i; q = j; }
    if (off < 1e-15) break; double t = .5 * atan2(2 * A[p][q], A[p][p] - A[q][q]), c = cos(t), S = sin(t);
    for (int i = 0; i < s; i++) { double a = A[i][p], b = A[i][q]; A[i][p] = c * a + S * b; A[i][q] = -S * a + c * b; }
    for (int i = 0; i < s; i++) { double a = A[p][i], b = A[q][i]; A[p][i] = c * a + S * b; A[q][i] = -S * a + c * b; } }
  double m = -1e9; for (int i = 0; i < s; i++) if (A[i][i] > m) m = A[i][i]; return m;
}
static double score(const Net *N, double th, int what) {
  run(N, th); if (Z < 1e-9) return -9;
  if (what == 0) { double A[MS][MS]; for (int a = 0; a < s; a++) for (int b = 0; b < s; b++) A[a][b] = (P2[a][b] + P2[b][a]) / Z - (P1[0][a] * P1[1][b] + P1[0][b] * P1[1][a]) / Z / Z; return topeig(A); }
  if (what == 1) { double pr = EY[0] / Z * EY[1] / Z * EY[2] / Z; return pr > 1e-12 ? E3 / Z / pr : 0; }
  double best = 9; int f0 = N->to[2 * L] >> 1, f1 = N->to[2 * L + 1] >> 1;
  if (what == 3 && (f0 >= L || f1 >= L)) return -9;
  for (int k = 0; k < L; k++) { if (what == 3 && k != f0 && k != f1) continue; if (zc[k][0] < 1e-12 || zc[k][1] < 1e-12) return -9;
    double d0 = cond[k][1][0] / zc[k][1] - cond[k][0][0] / zc[k][0], d1 = cond[k][1][1] / zc[k][1] - cond[k][0][1] / zc[k][0];
    double n = d0 * d0 + d1 * d1, v = n < 1e-20 ? 0 : d0 * d1 / n; if (v < best) best = v; }
  return best;
}
static void randnet(Net *N) { int t = 2 * L + s; for (int i = 0; i < t; i++) N->to[i] = i; for (int i = t - 1; i > 0; i--) { int j = (int)(rnd() * (i + 1)), x = N->to[i]; N->to[i] = N->to[j]; N->to[j] = x; } for (int k = 0; k < L; k++) N->u[k] = .02 + .96 * rnd(); for (int i = 0; i < s; i++) N->h[i] = rnd(); }
int main(int ac, char **av) {
  L = atoi(av[1]); s = atoi(av[2]); double secs = atof(av[3]); srand48(ac > 4 ? atoi(av[4]) : 5);
  const char *nm[] = {"L2 top eigenvalue (bad if > 0)", "L3 ratio (bad if > 1)", "GN best crossing (bad if > 0)", "F first crossings (bad if > 0)"};
  double ths[] = {0, 1, 2, 3};
  for (int what = 0; what < 4; what++) for (int t = 0; t < 4; t++) {
    double best = -99; Net B; memset(&B, 0, sizeof B); clock_t t0 = clock(); long ev = 0; int st = 0, bad = what == 1 ? 1 : 0; long nbad = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs / 16) {
      Net c; randnet(&c); double cur = score(&c, ths[t], what); st++;
      for (int k = 0, no = 0; k < 2000 && no < 300; k++) { Net d = c; double z = rnd(); int T = 2 * L + s;
        if (z < .4) { int i = (int)(rnd() * T), j = (int)(rnd() * T), x = d.to[i]; d.to[i] = d.to[j]; d.to[j] = x; } else if (z < .8) { int i = (int)(rnd() * L); d.u[i] = rnd() < .5 ? .001 + .998 * rnd() : fmin(.999, fmax(.001, d.u[i] + .1 * (rnd() - .5))); } else d.h[(int)(rnd() * s)] = rnd() < .3 ? (rnd() < .5) : rnd();
        double v = score(&d, ths[t], what); ev++; if (v > cur + 1e-13) { cur = v; c = d; no = 0; } else no++; }
      if (cur > bad + 1e-9) nbad++;
      if (cur > best) { best = cur; B = c; } }
    printf("L=%d s=%d theta=%.0f  %-34s max=%.9f  starts %d bad starts %ld evaluations %ld\n", L, s, ths[t], nm[what], best, st, nbad, ev);
    if (best > bad + 1e-9 && ths[t] < 1.5) { printf("  wiring:"); for (int i = 0; i < 2 * L + s; i++) printf(" %d", B.to[i]); printf("\n  u:"); for (int k = 0; k < L; k++) printf(" %.4f", B.u[k]); printf("\n  h:"); for (int i = 0; i < s; i++) printf(" %.4f", B.h[i]); printf("\n"); }
    fflush(stdout);
  }
  return 0;
}
