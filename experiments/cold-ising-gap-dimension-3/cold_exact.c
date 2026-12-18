/* memory: "first" under 600 MB, "cube" 2.2 GB, "corner5" 4.5 GB; time: 5 min, 30 min, 90 min (estimates); one core; no packages, cc and libm
   cc -O3 -march=native -o cold_exact cold_exact.c -lm ;  ./cold_exact first ;  ./cold_exact cube ;  ./cold_exact corner5
   Smallest eigenvalue by Lanczos (two vectors) on complete lists of states.
   corner: plane partitions in an a x b x c box, sum over pairs that differ in one site of (f-f')^2, f = 0 outside the box.
           plane = 1: Young diagrams (a = 1, the direction of a doesn't exist).
   droplet: all non-empty subsets of a p x q x r box, plus outside; neutral flips (g-g')^2, and g^2 for each flip that lowers the energy. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t I;
#define PM 1000
static int fault = 0;

/* ---- smallest eigenvalue of a symmetric tridiagonal matrix, by counting signs ---- */
static double lowest(const double *al, const double *be, int m) {
  double lo = -1.0, hi = 200.0;
  for (int it = 0; it < 90; it++) {
    double x = 0.5 * (lo + hi), q = al[0] - x;
    int neg = q < 0;
    for (int i = 1; i < m && !neg; i++) {
      if (q == 0) q = 1e-300;
      q = al[i] - x - be[i - 1] * be[i - 1] / q;
      neg = q < 0;
    }
    if (neg) hi = x; else lo = x;
  }
  return 0.5 * (lo + hi);
}

/* w := H v - b w */
typedef void (*Apply)(const double *v, double *w, double b);

static double lanczos(Apply f, I n, I skip, int maxit, double tol) {
  double *v = malloc(n * sizeof(double)), *w = calloc(n, sizeof(double));
  double al[2000], be[2000], old = 1e9, now = 0, s = 0;
  if (!v || !w) { printf("no memory\n"); exit(1); }
  uint64_t r = 88172645463325252ull;
  for (I i = 0; i < n; i++) {
    r ^= r << 13; r ^= r >> 7; r ^= r << 17;
    v[i] = i < skip ? 0 : 1.0 + 0.5 * (double)(r >> 11) / 9007199254740992.0;
    s += v[i] * v[i];
  }
  s = 1 / sqrt(s);
  for (I i = 0; i < n; i++) v[i] *= s;
  double b = 0;
  int m = 0;
  while (m < maxit) {
    f(v, w, b);
    double a = 0;
    for (I i = 0; i < n; i++) a += v[i] * w[i];
    s = 0;
    for (I i = 0; i < n; i++) { w[i] -= a * v[i]; s += w[i] * w[i]; }
    al[m] = a;
    b = sqrt(s);
    be[m] = b;
    m++;
    now = lowest(al, be, m);
    if (m % 10 == 0) {
      if (n > 5000000) { printf("    step %d  %.10f\n", m, now); fflush(stdout); }
      if (fabs(now - old) < tol) break;
      old = now;
    }
    if (b < 1e-13) break;
    s = 1 / b;
    for (I i = 0; i < n; i++) w[i] *= s;
    double *t = v; v = w; w = t;
  }
  if (m >= maxit) { printf("    not converged after %d steps\n", m); fault = 1; }
  free(v); free(w);
  return now;
}

/* ---- corner ---- */
static int A, Bb, Cc, P, plane, part[PM][12], nup[PM], up[PM][12], ndn[PM], dn[PM][12];
static char sub[PM][PM];            /* sub[p][q]: q inside p */
static I *off[12], cnt[12][PM];     /* off[d][p*P+q]: number of states before row d = q, given row d-1 = p */

static void rows(int *h, int j, int top) {
  if (j == Bb) {
    if (P == PM) { printf("too many rows\n"); exit(1); }
    memcpy(part[P++], h, Bb * sizeof(int));
    return;
  }
  for (int q = 0; q <= top; q++) { h[j] = q; rows(h, j + 1, q); }
}

static const double *Vv;
static double *Ww, Bc;

/* rows 1..A-1 fixed in r; base = rank without the part of row A */
static void block(int *r, I base) {
  I d[200];
  int nd = 0, p = r[A - 1];                        /* p = row A-1, or the full row if A = 1 */
  for (int k = 1; k <= A - 2; k++) {
    int x = r[k], par = r[k - 1], ch = r[k + 1];
    for (int e = 0; e < nup[x] + ndn[x]; e++) {
      int q = e < nup[x] ? up[x][e] : dn[x][e - nup[x]];
      if (!sub[par][q] || !sub[q][ch]) continue;
      d[nd++] = off[k][par * P + q] - off[k][par * P + x] + off[k + 1][q * P + ch] - off[k + 1][x * P + ch];
    }
  }
  I bq[30];
  int qq[30], nq = 0;
  if (A > 1) {
    int par = r[A - 2];
    for (int e = 0; e < nup[p] + ndn[p]; e++) {
      int q = e < nup[p] ? up[p][e] : dn[p][e - nup[p]];
      if (!sub[par][q]) continue;
      qq[nq] = q;
      bq[nq++] = base + off[A - 1][par * P + q] - off[A - 1][par * P + p];
    }
  }
  const I *op = off[A] + p * P;
  for (int x = 0; x < P; x++) {
    if (!sub[p][x]) continue;
    I i = base + op[x];
    int first = A > 1 ? r[1] : x, deg = nd;
    double s = 0;
    for (int k = 0; k < nd; k++) s += Vv[i + d[k]];
    for (int k = 0; k < nq; k++)
      if (sub[qq[k]][x]) { s += Vv[bq[k] + off[A][qq[k] * P + x]]; deg++; }
    for (int e = 0; e < nup[x]; e++)
      if (sub[p][up[x][e]]) { s += Vv[base + op[up[x][e]]]; deg++; }
    for (int e = 0; e < ndn[x]; e++) { s += Vv[base + op[dn[x][e]]]; deg++; }
    deg += (part[first][0] == Cc) + (part[first][Bb - 1] >= 1);
    if (!plane) deg += part[x][0] >= 1;
    Ww[i] = deg * Vv[i] - s - Bc * Ww[i];
  }
}

static void walk(int *r, int d, I base) {
  if (d == A) { block(r, base); return; }
  int p = r[d - 1];
  for (int x = 0; x < P; x++)
    if (sub[p][x]) { r[d] = x; walk(r, d + 1, base + off[d][p * P + x]); }
}

static void corner_apply(const double *v, double *w, double b) {
  int r[14];
  Vv = v; Ww = w; Bc = b;
  r[0] = P - 1;                                    /* the full row comes last */
  walk(r, 1, 0);
}

static double corner(int a, int b, int c, int pl) {
  int h[12];
  A = a; Bb = b; Cc = c; plane = pl; P = 0;
  rows(h, 0, c);
  for (int p = 0; p < P; p++) {
    nup[p] = ndn[p] = 0;
    for (int q = 0; q < P; q++) {
      int in = 1, dif = 0;
      for (int j = 0; j < b; j++) { in &= part[q][j] <= part[p][j]; dif += part[p][j] - part[q][j]; }
      sub[p][q] = in;
      if (in && dif == 1) dn[p][ndn[p]++] = q;
    }
  }
  for (int p = 0; p < P; p++)
    for (int q = 0; q < P; q++)
      if (sub[q][p]) {
        int dif = 0;
        for (int j = 0; j < b; j++) dif += part[q][j] - part[p][j];
        if (dif == 1) up[p][nup[p]++] = q;
      }
  for (int p = 0; p < P; p++) cnt[a][p] = 1;
  for (int d = a; d >= 1; d--) {
    off[d] = realloc(off[d], (size_t)P * P * sizeof(I));
    for (int p = 0; p < P; p++) {
      I s = 0;
      for (int q = 0; q < P; q++) { off[d][p * P + q] = s; if (sub[p][q]) s += cnt[d][q]; }
      cnt[d - 1][p] = s;
    }
  }
  I n = cnt[0][P - 1];
  double m = 1;
  for (int i = 1; i <= a; i++) for (int j = 1; j <= b; j++) m *= (double)(i + j + c - 1) / (i + j - 1);
  if (fabs(m - (double)n) > 0.5) { printf("  WRONG number of states %lld, should be %.1f\n", (long long)n, m); fault = 1; }
  double x = lanczos(corner_apply, n, 0, 1500, 1e-10);
  int R = c > b ? c : b;
  printf("  %s %dx%dx%d  states %lld  value %.8f  R*value %.5f\n", pl ? "plane" : "space", a, b, c, (long long)n, x, R * x);
  fflush(stdout);
  return x;
}

/* ---- droplets ---- */
static int S, half;
static uint32_t nb[32];

static void drop_apply(const double *v, double *w, double b) {
  uint32_t n = 1u << S;
  w[0] = 0;
  for (uint32_t D = 1; D < n; D++) {
    double s = 0;
    int deg = 0;
    for (int k = 0; k < S; k++) {
      int c = __builtin_popcount(D & nb[k]);
      if (c == half) { s += v[D ^ (1u << k)]; deg++; }
      else deg += (D >> k & 1) ? c < half : c > half;
    }
    w[D] = deg * v[D] - s - b * w[D];
  }
}

static double droplet(int p, int q, int r, int hf) {
  S = p * q * r; half = hf;
  for (int x = 0; x < p; x++) for (int y = 0; y < q; y++) for (int z = 0; z < r; z++) {
    uint32_t m = 0;
#define ID(X, Y, Z) (1u << (((X) * q + (Y)) * r + (Z)))
    if (x) m |= ID(x - 1, y, z);
    if (x < p - 1) m |= ID(x + 1, y, z);
    if (y) m |= ID(x, y - 1, z);
    if (y < q - 1) m |= ID(x, y + 1, z);
    if (z) m |= ID(x, y, z - 1);
    if (z < r - 1) m |= ID(x, y, z + 1);
    nb[(x * q + y) * r + z] = m;
  }
  double e = lanczos(drop_apply, (I)1 << S, 1, 1500, 1e-10);
  int L = p > q ? p : q;
  if (r > L) L = r;
  printf("  %s %dx%dx%d  sets 2^%d  value %.8f  L*value %.5f\n", hf == 2 ? "plane" : "space", p, q, r, S, e, L * e);
  fflush(stdout);
  return e;
}

static void expo(double a, double b, double x, double y) {
  printf("      exponent %.4f\n", -log(y / x) / log(b / a));
  fflush(stdout);
}

int main(int c, char **v) {
  const char *m = c > 1 ? v[1] : "first";
  if (!strcmp(m, "first")) {
    printf("== corner, control in the plane (must go to exponent 1)\n");
    double o = corner(1, 1, 1, 1), n;
    if (fabs(o - (2 - sqrt(2))) > 1e-8) { printf("  WRONG\n"); fault = 1; }
    for (int R = 2; R <= 6; R++) { n = corner(1, R, R, 1); expo(R - 1, R, o, n); o = n; }
    printf("== corner in space\n");
    o = corner(1, 1, 1, 0);
    if (fabs(o - (5 - sqrt(13)) / 2) > 1e-8) { printf("  WRONG\n"); fault = 1; }
    for (int R = 2; R <= 4; R++) { n = corner(R, R, R, 0); expo(R - 1, R, o, n); o = n; }
    corner(2, 2, 6, 0); corner(2, 6, 2, 0); corner(6, 2, 2, 0);
    printf("  (the last three have to be equal)\n");
    corner(2, 4, 8, 0); corner(3, 4, 6, 0); corner(3, 5, 5, 0); corner(4, 4, 5, 0);
    printf("== droplets, control in the plane\n");
    o = droplet(1, 1, 1, 2);
    for (int L = 2; L <= 5; L++) { n = droplet(L, L, 1, 2); expo(L - 1, L, o, n); o = n; }
    printf("== droplets in space\n");
    o = droplet(1, 1, 1, 3);
    n = droplet(2, 2, 2, 3); expo(1, 2, o, n);
    droplet(2, 2, 5, 3); droplet(2, 5, 2, 3);
    printf("  (the last two have to be equal)\n");
    droplet(2, 3, 3, 3); droplet(2, 3, 4, 3); droplet(2, 2, 6, 3);
  } else if (!strcmp(m, "cube")) {
    double o = droplet(2, 2, 2, 3), n = droplet(3, 3, 3, 3);
    expo(2, 3, o, n);
  } else if (!strcmp(m, "corner5")) {
    double o = corner(4, 4, 4, 0), n = corner(5, 5, 5, 0);
    expo(4, 5, o, n);
  }
  printf(fault ? "SOMETHING IS WRONG\n" : "ALL CHECKS AS WANTED\n");
  return 0;
}
