/* Limit of narrow wedges, three particles.  Survivors of a death: y with clock e^(2 l) >= 1, z with clock 1 (l >= 0).  Donor each with chance 1/2.
   Per step, summed over the three choices of the one that dies (u), others x, w, clocks k:
     A = sum (k_x+k_w) int f_x f_w(s) int_0^s f_u(r) [r^2 + r a(s-r)] dr ds              explicit part, if the pair satisfies u >= int a f f ds
     E = c_0 { sum int f_u (k_x S_w X_x + k_w S_x X_w) ds + 3 sum (k_x+k_w) int r f_u S_x S_w dr },  X = int_0^s S;   the error is <= E sup|R|
     G = (1/2) E log(max-min of three) - (1/2) E log(max of two)
   a(s) = b s + (2-b)(s-s0)^+ may depend on l.  Allowed if COND = int f_y f_z [g_y+g_z-a] ds / int s f_y f_z ds >= 0 for all places, g_y = int_0^s f_y(t) [2t + a(s-t)] dt.
   Wanted: one mu with A + mu G >= E sup|R| in all states.  Printed: the largest sup|R| for which such a mu exists, and the range of mu for some values.
   rho_0 = int (f_y S_z F_z - f_z S_y F_y) dt;  sup|R| <= 3 sup|rho_0|.
   Floating point at single states, no proof.   cc -O3 -o remainder remainder.c -lm;  ./remainder [step in log t] */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#define KM 2700
#define M 14
#define NL 8
#define NA 4
#define c0 .48394145
static const double LO = -24, HI = 1.6, AB[NA] = {1.1, 1.1, .9, 0}, AS[NA] = {.025, .05, .1, 1e9};   /* the last one is a = 0, always allowed */
static const double L[NL] = {0, .1, .25, .5, 1, 1.5, 2, 3}, P[M] = {.001, .003, .01, .025, .05, .08, .12, .17, .22, .28, .34, .4, .45, .5};
static double d, T[KM], LG[KM], A[NL][M][M], E[NL][M][M], G[NL][M][M];
static int K;
typedef struct { double f[KM], F[KM], X[KM], g[NA][KM], Q[NA][KM], k; } Law; /* f in log t */
static Law Z[M], Y[M];
static double a(int i, double s) { return AB[i] * s + (s > AS[i] ? (2 - AB[i]) * (s - AS[i]) : 0); }
static double dens(double y, double t) {
  double s = 0;
  if (t < .3) { for (int k = -4; k <= 4; k++) { double x = y + 2 * k; s += x * exp(-x * x / (2 * t)); x = 1 - y + 2 * k; s += x * exp(-x * x / (2 * t)); } return s / sqrt(2 * M_PI * t * t * t); }
  if (t > 60) return 0;
  for (int k = 1; k < 12; k += 2) s += 2 * M_PI * k * sin(k * M_PI * y) * exp(-k * k * M_PI * M_PI * t / 2);
  return s;
}
static void law(Law *q, double y, double kap) {
  q->k = kap; q->F[0] = 0; q->X[0] = T[0];
  for (int k = 0; k < K; k++) q->f[k] = dens(y, kap * T[k]) * kap * T[k];
  for (int k = 1; k < K; k++) {
    q->F[k] = q->F[k - 1] + d * (q->f[k - 1] + q->f[k]) / 2;
    q->X[k] = q->X[k - 1] + d * ((1 - q->F[k - 1]) * T[k - 1] + (1 - q->F[k]) * T[k]) / 2;
  }
  for (int i = 0; i < NA; i++) for (int k = 0; k < K; k++) {
    double g = 0, Q = 0;
    for (int r = 0; r <= k; r++) { double h = q->f[r] * (r == k ? .5 : 1), v = a(i, T[k] - T[r]); g += h * (2 * T[r] + v); Q += h * T[r] * (T[r] + v); }
    q->g[i][k] = g * d; q->Q[i][k] = Q * d;
  }
}
static double logrange(const Law **q) {
  double s = 0;
  for (int n = 0; n < K; n++) {
    double in[3] = {0};
    if (q[0]->f[n] + q[1]->f[n] + q[2]->f[n] < 1e-12) continue;
    for (int l = n + 1; l < K; l++) { double lg = LO + n * d + LG[l - n];
      for (int c = 0; c < 3; c++) { const Law *x = q[(c + 1) % 3], *y = q[(c + 2) % 3]; in[c] += lg * (x->f[l] * (y->F[l] - y->F[n]) + y->f[l] * (x->F[l] - x->F[n])); } }
    for (int c = 0; c < 3; c++) s += q[c]->f[n] * in[c];
  }
  return s * d * d;
}
static int range(double R, int h0, int h1, double *lo, double *hi, int *wl, int *wh) { /* mu with A + mu G >= E R for l number h0..h1-1; states that bind */
  *lo = 0; *hi = 1e9; *wl = *wh = -1;
  for (int h = h0; h < h1; h++) for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) {
    double x = A[h][i][j] - E[h][i][j] * R, g = G[h][i][j]; int c = h * M * M + i * M + j;
    if (g > 0) { if (-x / g > *lo) { *lo = -x / g; *wl = c; } } else if (x / -g < *hi) { *hi = x / -g; *wh = c; } }
  return *lo <= *hi;
}
static double largest(int h0, int h1) {
  double p = 0, q = 2, u, v; int i, j;
  for (int n = 0; n < 40; n++) { double m = (p + q) / 2; if (range(m, h0, h1, &u, &v, &i, &j)) p = m; else q = m; }
  return p;
}
static void state(int c) { if (c < 0) printf("none"); else printf("l %.2f, y %.3f, z %.3f", L[c / (M * M)], P[c / M % M], P[c % M]); }
int main(int n, char **v) {
  d = n > 1 ? atof(v[1]) : .04; K = (int)((HI - LO) / d) + 1;
  if (K > KM) return 1;
  for (int k = 0; k < K; k++) { T[k] = exp(LO + k * d); LG[k] = k ? log(expm1(k * d)) : 0; }
  for (int i = 0; i < M; i++) law(&Z[i], P[i], 1);
  printf("step %g\n    l | smallest COND for a = (1.1,.025) (1.1,.05) (.9,.1) | a used | largest |rho_0| at y, z | largest sup|R| for this l alone\n", d);
  double mass = 0;
  for (int h = 0; h < NL; h++) {
    double cm[NA] = {9, 9, 9, 9}, rm = 0; int ri = 0, rj = 0, use = 0;
    for (int i = 0; i < M; i++) { law(&Y[i], P[i], exp(2 * L[h])); mass = fmax(mass, fabs(Y[i].F[K - 1] - 1)); }
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) {
      const Law *y = &Y[i], *z = &Z[j]; double N = 0, c[NA] = {0}, r = 0;
      for (int k = 0; k < K; k++) {
        double ff = y->f[k] * z->f[k] / T[k];
        N += ff * T[k];
        for (int b = 0; b < NA; b++) c[b] += ff * (y->g[b][k] + z->g[b][k] - a(b, T[k]));
        r += d * (y->f[k] * (1 - z->F[k]) * z->F[k] - z->f[k] * (1 - y->F[k]) * y->F[k]);
      }
      if (N > 1e-9) for (int b = 0; b < NA; b++) cm[b] = fmin(cm[b], c[b] / N);
      if (fabs(r) > fabs(rm)) { rm = r; ri = i; rj = j; }
    }
    while (use < NA - 1 && cm[use] < 0) use++;
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) {
      const Law *y = &Y[i], *z = &Z[j]; double A1 = 0, E1 = 0, g = 0, m = 0;
      for (int k = 0; k < K; k++) m += (LO + k * d) * (y->f[k] * z->F[k] + z->f[k] * y->F[k]);
      for (int s = 0; s < 2; s++) {
        const Law *q[3] = {y, z, s ? z : y};
        for (int c = 0; c < 3; c++) { const Law *u = q[c], *x = q[(c + 1) % 3], *w = q[(c + 2) % 3]; double kk = x->k + w->k;
          for (int k = 0; k < K; k++) { double Sx = 1 - x->F[k], Sw = 1 - w->F[k];
            A1 += .5 * d * kk * x->f[k] * w->f[k] / T[k] * u->Q[use][k];
            E1 += .5 * d * c0 * u->f[k] * (x->k * Sw * x->X[k] + w->k * Sx * w->X[k] + 3 * kk * T[k] * Sx * Sw); } }
        g += .25 * logrange(q);
      }
      A[h][i][j] = A1; E[h][i][j] = E1; G[h][i][j] = g - .5 * m * d;
    }
    printf("%5.2f | %8.4f %8.4f %8.4f | %d | %8.4f  %.3f %.3f | %.4f\n", L[h], cm[0], cm[1], cm[2], use, rm, P[ri], P[rj], largest(h, h + 1));
    fflush(stdout);
  }
  printf("largest error of the total mass %.1e\n", mass);
  printf("at l = 0, y = z = 1/2: A/E = %.4f, G/E = %.4f, G = %.4f\n", A[0][M - 1][M - 1] / E[0][M - 1][M - 1], G[0][M - 1][M - 1] / E[0][M - 1][M - 1], G[0][M - 1][M - 1]);
  printf("at l = 3, y = z = 1/2: A/E = %.4f, G/E = %.4f, G = %.4f\n", A[NL - 1][M - 1][M - 1] / E[NL - 1][M - 1][M - 1], G[NL - 1][M - 1][M - 1] / E[NL - 1][M - 1][M - 1], G[NL - 1][M - 1][M - 1]);
  printf("LARGEST sup|R| with one mu for all states: %.4f   (with l = 0 only: %.4f)\n", largest(0, NL), largest(0, 1));
  static const double R[5] = {.28, .25, .22, .18, .12};
  for (int q = 0; q < 5; q++) { double lo, hi; int wl, wh, ok = range(R[q], 0, NL, &lo, &hi, &wl, &wh);
    printf("sup|R| = %.2f: mu from %.4f (", R[q], lo); state(wl); printf(") to %.4f (", hi); state(wh); printf(")%s\n", ok ? "" : "  EMPTY"); }
  return 0;
}
