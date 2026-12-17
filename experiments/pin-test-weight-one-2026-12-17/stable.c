// stable.c : is F_theta(x,y) = sum over states of weight * theta^(closed loops) * prod_i (x_i + y_sigma(i)) real stable?
// Random networks of L crossings with s sources and s sinks (as in nodes.c). A multiaffine real polynomial is stable exactly if
// f10 f01 - f00 f11 >= 0 for every pair of variables and all real values of the others (Braenden). We search for violations.
// Test S: F_theta itself.   Test R: the law of sigma (theta = 1 inside) reweighted by the factor c on {sigma(0) = 0}; closing the wire 0 -> 0 with
// weight 2 after this reweighting is the same as closing it with weight 2c.
// Printed: largest value of (f00 f11 - f10 f01) / (|f00 f11| + |f10 f01|), relative rounding 1e-12; > 0 means "not stable".
// Use: ./stable L s seconds seed
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define ML 10
#define MS 4
static int L, s, np, pm[24][MS];
typedef struct { int to[2 * ML + MS]; double u[ML], z[2 * MS]; int a, b; } Net;
static double law[24];
static double rnd(void) { return drand48(); }
static void getlaw(const Net *N, double th) {
  memset(law, 0, sizeof law); int W = 2 * L;
  for (int c = 0; c < 1 << L; c++) {
    double w = 1; for (int k = 0; k < L; k++) w *= c >> k & 1 ? N->u[k] : 1 - N->u[k];
    int seen = 0, sig[MS];
    for (int i = 0; i < s; i++) { int x = N->to[W + i]; while (x < W) { seen |= 1 << x; x = N->to[x ^ (c >> (x >> 1) & 1)]; } sig[i] = x - W; }
    for (int x0 = 0; x0 < W; x0++) if (!(seen >> x0 & 1)) { w *= th; int x = x0; while (!(seen >> x & 1)) { seen |= 1 << x; x = N->to[x ^ (c >> (x >> 1) & 1)]; } }
    if (w == 0) continue;
    for (int r = 0; r < np; r++) { int ok = 1; for (int i = 0; i < s; i++) ok &= pm[r][i] == sig[i]; if (ok) { law[r] += w; break; } }
  }
}
static double viol(const Net *N) {
  double f[2][2], z[2 * MS]; memcpy(z, N->z, sizeof z);
  for (int p = 0; p < 2; p++) for (int q = 0; q < 2; q++) { z[N->a] = p; z[N->b] = q; double t = 0; for (int r = 0; r < np; r++) if (law[r] != 0) { double g = law[r]; for (int i = 0; i < s; i++) g *= z[i] + z[s + pm[r][i]]; t += g; } f[p][q] = t; }
  double f00 = f[0][0], f10 = f[1][0] - f00, f01 = f[0][1] - f00, f11 = f[1][1] - f[1][0] - f[0][1] + f00;
  double n = fabs(f00 * f11) + fabs(f10 * f01), big = 0; for (int p = 0; p < 2; p++) for (int q = 0; q < 2; q++) big += fabs(f[p][q]);
  if (n < 1e-6 * big * big || n < 1e-12) return -1; return (f00 * f11 - f10 * f01) / n;
}
static double gau(void) { return (rnd() < .5 ? -1 : 1) * exp(3 * (rnd() - .5)) * (rnd() < .1 ? 0 : 1); }
static void randnet(Net *N) { int t = 2 * L + s; for (int i = 0; i < t; i++) N->to[i] = i; for (int i = t - 1; i > 0; i--) { int j = (int)(rnd() * (i + 1)), x = N->to[i]; N->to[i] = N->to[j]; N->to[j] = x; } for (int k = 0; k < L; k++) N->u[k] = .02 + .96 * rnd(); }
static void randpt(Net *N) { for (int i = 0; i < 2 * s; i++) N->z[i] = gau(); N->a = (int)(rnd() * 2 * s); do N->b = (int)(rnd() * 2 * s); while (N->b == N->a); }
int main(int ac, char **av) {
  L = atoi(av[1]); s = atoi(av[2]); double secs = atof(av[3]); srand48(ac > 4 ? atoi(av[4]) : 5);
  int id[4] = {0, 1, 2, 3}; np = 0; for (int c = 0; c < 256; c++) { int v[4] = {c & 3, c >> 2 & 3, c >> 4 & 3, c >> 6 & 3}, ok = 1; for (int i = 0; i < s; i++) { ok &= v[i] < s; for (int j = 0; j < i; j++) ok &= v[i] != v[j]; } for (int i = s; i < 4; i++) ok &= v[i] == 0; if (ok) { memcpy(pm[np++], v, sizeof v); } } (void)id;
  double val[2][8] = {{0, .5, 1, 1.5, 2, 2.5, 3, 4}, {0, .25, .5, .75, 1, 1.25, 1.5, 2}};
  for (int test = 0; test < 2; test++) for (int t = 0; t < 8; t++) {
    double best = -9; Net B; memset(&B, 0, sizeof B); clock_t t0 = clock(); long nets = 0, bad = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs / 16) {
      Net c; randnet(&c); double cur = -9; nets++;
      for (int round = 0; round < 6; round++) {
        Net d = c; if (round) { if (rnd() < .5) { int T = 2 * L + s, i = (int)(rnd() * T), j = (int)(rnd() * T), x = d.to[i]; d.to[i] = d.to[j]; d.to[j] = x; } else d.u[(int)(rnd() * L)] = rnd(); }
        getlaw(&d, test ? 1 : val[0][t]); if (test) for (int r = 0; r < np; r++) if (pm[r][0] == 0) law[r] *= val[1][t];
        double lb = -9; Net lB = d;
        for (int rs = 0; rs < 6; rs++) { Net e = d; if (rs || !round) randpt(&e); double v = viol(&e);
          for (int k = 0, no = 0; k < 600 && no < 80; k++) { Net g = e; int i = (int)(rnd() * 2 * s); g.z[i] = rnd() < .3 ? gau() : g.z[i] * (1 + .3 * (rnd() - .5)) + .02 * (rnd() - .5); double w = viol(&g); if (w > v + 1e-13) { v = w; e = g; no = 0; } else no++; }
          if (v > lb) { lb = v; lB = e; } }
        if (lb > cur) { cur = lb; c = lB; }
      }
      if (cur > 1e-7) bad++; if (cur > best) { best = cur; B = c; }
    }
    printf("L=%d s=%d %s=%.2f  max violation %.9f  networks %ld bad %ld\n", L, s, test ? "R factor" : "S theta", val[test][t], best, nets, bad);
    if (best > 1e-7 && val[test][t] <= (test ? 1 : 2)) { printf("  wiring:"); for (int i = 0; i < 2 * L + s; i++) printf(" %d", B.to[i]); printf("\n  u:"); for (int k = 0; k < L; k++) printf(" %.4f", B.u[k]); printf("\n  z:"); for (int i = 0; i < 2 * s; i++) printf(" %.4f", B.z[i]); printf("  pair %d %d\n", B.a, B.b); }
    fflush(stdout);
  }
  return 0;
}
