// pintest.c : is the "pin test" true for cycle weight theta below 2?  Tiny exact cases only (seconds on one core).
// Random permutation pi of {0..n-1} = product of L independent Bernoulli transpositions (probabilities u_l).
// Pins J = T u E; sigma = next pin along the cycles; a cycle without pins has weight theta.
// Quantity 1: rho = P(T in sigma(T)) / prod_{j in T} P(j in sigma(T)).   theta = 2: rho <= 1 is a theorem (stable polynomials).
// Quantity 2: kap = P(T in sigma(T))^(1/m) / mean_j P(j in sigma(T)).    kap <= C is what the proof for Z^d needs.
// Hill climbing over the u_l and over the word of transpositions; prints the largest values found.
// Use: cc -O2 -o pintest pintest.c -lm ; ./pintest n m e seconds
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXF 5040
#define MAXL 40
static int n, F, perm[MAXF][8], tr[32][2], nt, mult[32][MAXF], miss[MAXF], pres[MAXF];
static double q[MAXF], q2[MAXF];
static int rankp(const int *p) { int r = 0; for (int i = 0; i < n; i++) { int c = 0; for (int j = i + 1; j < n; j++) c += p[j] < p[i]; r = r * (n - i) + c; } return r; }
static void unrank(int r, int *p) { int c[8], used[8] = {0}; for (int i = n - 1; i >= 0; i--) { c[i] = r % (n - i); r /= (n - i); } for (int i = 0; i < n; i++) { int k = c[i]; for (int v = 0; v < n; v++) if (!used[v]) { if (k == 0) { p[i] = v; used[v] = 1; break; } k--; } } }
static double rnd(void) { return drand48(); }
typedef struct { int L, w[MAXL]; double u[MAXL]; } Circ;
static void dist(const Circ *c) {
  memset(q, 0, sizeof(double) * F); int id[8]; for (int i = 0; i < n; i++) id[i] = i; q[rankp(id)] = 1;
  for (int l = 0; l < c->L; l++) { const int *M = mult[c->w[l]]; double u = c->u[l]; for (int k = 0; k < F; k++) q2[k] = (1 - u) * q[k] + u * q[M[k]]; memcpy(q, q2, sizeof(double) * F); }
}
static void eval(const Circ *c, int m, double th, double *rho, double *kap) {
  dist(c); double pw[9]; pw[0] = 1; for (int i = 1; i < 9; i++) pw[i] = pw[i - 1] * th;
  double Z = 0, H = 0, p[8] = {0}; int full = (1 << m) - 1;
  for (int k = 0; k < F; k++) { double w = q[k] * pw[miss[k]]; Z += w; if (pres[k] == full) H += w; for (int j = 0; j < m; j++) if (pres[k] >> j & 1) p[j] += w; }
  double pr = 1, me = 0; for (int j = 0; j < m; j++) { pr *= p[j] / Z; me += p[j] / Z / m; }
  *rho = pr > 1e-14 ? H / Z / pr : 0; *kap = me > 1e-7 ? pow(H / Z, 1.0 / m) / me : 0;
}
int main(int ac, char **av) {
  n = atoi(av[1]); int m = atoi(av[2]), e = atoi(av[3]); double secs = atof(av[4]); srand48(ac > 5 ? atoi(av[5]) : 7);
  F = 1; for (int i = 2; i <= n; i++) F *= i;
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { tr[nt][0] = a; tr[nt][1] = b; nt++; }
  for (int k = 0; k < F; k++) {
    unrank(k, perm[k]); int *p = perm[k];
    for (int t = 0; t < nt; t++) { int r[8]; for (int i = 0; i < n; i++) r[i] = p[i] == tr[t][0] ? tr[t][1] : p[i] == tr[t][1] ? tr[t][0] : p[i]; mult[t][k] = rankp(r); }
    int J = m + e, seen[8] = {0}; pres[k] = 0;
    for (int i = 0; i < J; i++) { int x = p[i]; seen[i] = 1; while (x >= J) { seen[x] = 1; x = p[x]; } if (i < m && x < m) pres[k] |= 1 << x; }
    miss[k] = 0; for (int i = J; i < n; i++) if (!seen[i]) { miss[k]++; int x = i; while (!seen[x]) { seen[x] = 1; x = p[x]; } }
  }
  double ths[] = {0, 0.5, 1, 1.5, 2, 3, 4, 6}; int nth = 8;
  for (int which = 0; which < 2; which++) for (int it = 0; it < nth; it++) {
    double th = ths[it], best = 0; Circ bc = {0}; clock_t t0 = clock(); long ev = 0; int starts = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs / (2 * nth)) {
      Circ c; c.L = 4 + (int)(rnd() * 20); for (int l = 0; l < c.L; l++) { c.w[l] = (int)(rnd() * nt); c.u[l] = rnd(); }
      double r, k; eval(&c, m, th, &r, &k); double cur = which ? k : r; starts++;
      for (int s = 0, bad = 0; s < 1500 && bad < 250; s++) {
        Circ d = c; int l = (int)(rnd() * d.L); double z = rnd();
        if (z < .15) d.w[l] = (int)(rnd() * nt); else if (z < .3) d.u[l] = rnd() < .5 ? 0 : 1; else if (z < .6) d.u[l] = rnd(); else { d.u[l] += .2 * (rnd() - .5); if (d.u[l] < 0) d.u[l] = 0; if (d.u[l] > 1) d.u[l] = 1; }
        eval(&d, m, th, &r, &k); ev++; double v = which ? k : r;
        if (v > cur + 1e-12) { cur = v; c = d; bad = 0; } else bad++;
      }
      if (cur > best) { best = cur; bc = c; }
    }
    printf("n=%d |T|=%d |E|=%d  %s  theta=%.2f  max=%.6f  (starts %d, evaluations %ld)\n", n, m, e, which ? "kap" : "rho", th, best, starts, ev);
    if (best > 1 + 1e-9 && th <= 2) { printf("   circuit:"); for (int l = 0; l < bc.L; l++) if (bc.u[l] > 0) printf(" (%d%d)%.3f", tr[bc.w[l]][0], tr[bc.w[l]][1], bc.u[l]); printf("\n"); }
  }
  return 0;
}
