/* Three Fleming-Viot particles on an interval, equal clocks: lower bounds for the two inequalities that give Sbar_3 > 0.
   T_y = lifetime of one Brownian motion in (0,1) from distance y to the nearer wall; density f, distribution function F, I(s) = int_0^s F.
   a(s) = b s + (2-b) (s-s0)^+,   g_y(s) = 2 s F_y(s) - (2-b) [I_y(s) - I_y(s-s0)].
   (COND)  int f_y f_z (g_y + g_z - a) ds >= 0 for all y, z in (0,1/2]
   (LOW)   mean over [0,1/2]^3 of phi > 4.5 * normal density at 1 = 1.08887, phi increasing, phi <= S_a = 2 sum over y of int f_x f_z g_y ds.
   On a box and a time cell every factor is bounded by its values at the ends:  f_z / q increases and q decreases in time (q = slope of f at the wall);
   f, g and F(s') - F(s) first increase and then decrease in y, so their minimum is at an end;  f_y / y decreases in y;  g and a increase in s.
   Corner y <= z <= z*: half-line, scaled.  Large times: the bracket in (COND) is >= 0.  Small times: explicit bound.
   Assumed: exp, erfc, sin, sqrt of the C library are right to a relative 1e-12.  Floating point with the margins MP, MG, MF below, not interval arithmetic.
   Build: cc -O3 -o bounds bounds.c -lm
   ./bounds scan                       point values on a coarse grid for several (b, s0): no bounds, only for the choice
   ./bounds prove b s0 [delta h M]     the bounds; delta = relative size of the boxes, h = log step in time, M = cells per direction (default .005 .005 128) */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define SPLIT 0.3
/* Margins for rounding, if the library is right to 1e-12:  f/y (images cancel for small y: error below 1e-9), g (error below 2e-11 s), F(s') - F(s) (error below 1e-11) */
#define MP 1e-8  /* relative */
#define MG 1e-9  /* times s */
#define MF 1e-10 /* absolute */
static double b, s0, h, *t, *q, *r, *w, *au;
static int NT;

static double *arr(size_t n) {
  double *p = calloc(n, sizeof(double));
  if (!p) { printf("no memory\n"); exit(1); }
  return p;
}
static double J(double a, double s) { /* int_0^s erfc(a / sqrt(2 r)) dr */
  double u = a / sqrt(2 * s);
  return u > 26 ? 0 : (s + a * a) * erfc(u) - a * sqrt(2 * s / M_PI) * exp(-u * u);
}
/* p = f_y / y, F, I at time s; way 1: images, way 2: sines */
static void life(double y, double s, int way, double *p, double *F, double *I) {
  double P = 0, G = 0, K = 0;
  if (way == 1) {
    double c = 1 / sqrt(2 * M_PI * s * s * s);
    if (y == 0) {
      P = 1;
      for (int n = 1; n < 9; n++) P += (n % 2 ? -2 : 2) * (1 - n * n / s) * exp(-n * n / (2 * s));
      P *= c; G = 1; K = s;
    } else {
      for (int n = 0; n < 8; n++) {
        double u = n + y, v = n + 1 - y, e = n % 2 ? -1 : 1;
        P += e * (u * exp(-u * u / (2 * s)) + v * exp(-v * v / (2 * s)));
        G += e * (erfc(u / sqrt(2 * s)) + erfc(v / sqrt(2 * s)));
        K += e * (J(u, s) + J(v, s));
      }
      P *= c / y;
    }
  } else {
    G = 1; K = s - y * (1 - y);
    for (int k = 1; k < 60; k += 2) {
      double m = k * M_PI, e = exp(-m * m * s / 2), z = sin(m * y);
      P += y == 0 ? 2 * m * m * e : 2 * m * z * e / y;
      G -= 4 / m * z * e;
      K += 8 / (m * m * m) * z * e;
    }
  }
  *p = P; *F = G; *I = K;
}
static double a_of(double s) { return b * s + (s > s0 ? (2 - b) * (s - s0) : 0); }
static void node(double y, double s, double *p, double *F, double *g) {
  double I, I2 = 0, x, z;
  life(y, s, s < SPLIT ? 1 : 2, p, F, &I);
  if (s > s0) life(y, s - s0, s - s0 < SPLIT ? 1 : 2, &x, &z, &I2);
  *g = y == 0 ? a_of(s) : 2 * s * *F - (2 - b) * (I - I2);
}
static void times(double first, double last) {
  NT = (int)ceil(log(last / first) / h);
  t = arr(NT + 1); q = arr(NT + 1); r = arr(NT + 1); w = arr(NT + 1); au = arr(NT + 1);
  for (int j = 0; j <= NT; j++) { double F, g; t[j] = first * exp(j * h); node(0, t[j], &q[j], &F, &g); }
  for (int j = 0; j < NT; j++) { r[j] = q[j + 1] / q[j]; w[j] = t[j + 1] - t[j]; au[j] = a_of(t[j + 1]) * (1 + 1e-12); }
}
static double min2(double x, double y) { return x < y ? x : y; }

/* sum of D * (lower or upper weights), D = gy + gz - au;  *n = sum of au * upper weights */
static double boxsum(int from, int to, const double *gy, const double *gz, const double *ly, const double *lz, const double *uy, const double *uz, double *n) {
#pragma clang fp reassociate(on)
  double s = 0, m = 0;
  for (int j = from; j < to; j++) {
    double D = gy[j] + gz[j] - au[j], up = uy[j] * uz[j], lo = ly[j] * lz[j];
    s += D > 0 ? D * lo : D * up;
    m += au[j] * up;
  }
  *n = m;
  return s;
}
static double three(const double *A, const double *B, const double *C, const double *D, const double *E, const double *F, const double *gx, const double *gy, const double *gz) {
#pragma clang fp reassociate(on)
  double s = 0;
  for (int j = 0; j < NT; j++) s += A[j] * (B[j] * gy[j] + C[j] * gz[j]) + D[j] * E[j] * gx[j];
  (void)F;
  return 2 * s;
}

static int cond(double delta) {
  int K = (int)ceil(log(0.5 / 0.005) / delta), Y = (int)ceil(log(0.5 / 0.005 * 20) / delta), bad = 0, wrong = 0;
  double zstar = 0.5 * exp(-K * delta);
  times(zstar * zstar / 81, 1.5);
  size_t L = NT + 1;
  double *PL = arr((Y + 2) * L), *PU = arr((Y + 2) * L), *G = arr((Y + 2) * L), *GM = arr((Y + 1) * L), *y = arr(Y + 2);
  for (int i = 0; i <= Y + 1; i++) {                                            /* node Y+1 is y = 0 */
    y[i] = i > Y ? 0 : 0.5 * exp(-i * delta);
    double *p = arr(L), F;
    for (int j = 0; j <= NT; j++) node(y[i], t[j], &p[j], &F, &G[i * L + j]);
    for (int j = 0; j < NT; j++) {
      PL[i * L + j] = p[j] * r[j] * sqrt(w[j]) * (1 - MP);
      PU[i * L + j] = p[j + 1] / r[j] * sqrt(w[j]) * (1 + MP);
      if (G[i * L + j + 1] < G[i * L + j] - 1e-11 * t[j] || p[j + 1] / q[j + 1] < p[j] / q[j] * (1 - 1e-10)) wrong++;
      if (i && (p[j] * y[i] > 1e-200) && PL[i * L + j] < PL[(i - 1) * L + j] * (1 - 1e-10)) wrong++;
    }
    free(p);
  }
  for (int j = 0; j <= NT; j++) {                                               /* control: g in y first up, then down */
    int down = 0;
    for (int i = Y; i >= 0; i--) {
      double d = G[i * L + j] - G[(i + 1) * L + j];
      if (d < -1e-11 * t[j]) down = 1;
      if (d > 1e-11 * t[j] && down) wrong++;
    }
  }
  for (int i = 0; i <= Y; i++) for (int j = 0; j < NT; j++) GM[i * L + j] = min2(G[i * L + j], G[(i + 1) * L + j]) - MG * t[j];
  double worst = 9, best = -9;
  int wy = 0, wz = 0;
  long boxes = 0;
  for (int k = 0; k < K; k++) {
    double z0 = y[k + 1];
    int from = 0;
    while (t[from + 1] <= z0 * z0 / 80) from++;
    double lost = 4 * b / (M_PI * z0 * z0) * exp(-z0 * z0 / (2 * t[from])) * 1.001;
    for (int m = k; m <= Y; m++) {
      double n, s = boxsum(from, NT, GM + m * L, GM + k * L, PL + m * L, PL + k * L, PU + (m + 1) * L, PU + (k + 1) * L, &n) - lost;
      boxes++;
      if (!(s > 1e-6 * n)) bad++;
      if (s / n < worst) { worst = s / n; wy = m; wz = k; }
      if (s / n > best) best = s / n;
    }
  }
  printf("(COND) z* = %.5f, y_min = %.6f, %d time cells from %.2e to %.2f, %ld boxes: smallest bound / int a f f = %.5f at y in [%.5f,%.5f], z in [%.5f,%.5f], largest %.3f; boxes not proved: %d; monotonicity violated on the grid: %d\n",
         zstar, y[Y], NT, t[0], t[NT], boxes, worst, y[wy + 1], y[wy], y[wz + 1], y[wz], best, bad, wrong);
  /* corner: half-line, z = 1, y = c in [0,1] */
  double T = s0 / (zstar * zstar), eps = 2 * (1 + (1 + zstar) * (1 + zstar) / s0) * exp(-(1 - 2 * zstar) / (2 * s0));
  int n = (int)floor(log(T * 80) / h), C = (int)ceil(log(20) / delta), cbad = 0;
  double cw = 9, at = 0;
  for (int i = 0; i <= C; i++) {
    double c1 = exp(-i * delta), c0 = i == C ? 0 : exp(-(i + 1) * delta), s = -2 * b * exp(-40.0) * 1.001, m = 0;
    for (int j = 0; j < n; j++) {
      double u = exp(j * h) / 80, v = exp((j + 1) * h) / 80, k = 2 - b;
#define GH(c) ((c) == 0 ? b * u : 2 * u * erfc((c) / sqrt(2 * u)) - k * J(c, u))
      double D = min2(GH(c0), GH(c1)) + GH(1.0) - b * v - MG * u;
      double lo = exp(-(1 + c1 * c1) / (2 * u)) / (v * v * v) * (v - u) * (1 - MP), up = exp(-(1 + c0 * c0) / (2 * v)) / (u * u * u) * (v - u) * (1 + MP);
      s += D > 0 ? D * lo : D * up;
      m += b * v * up;
    }
    if (!(s > 1e-3 * m && s > 100 * eps * m)) cbad++;
    if (s / m < cw) { cw = s / m; at = c1; }
  }
  printf("(COND) corner y <= z <= z*: half-line, tau up to %.0f, %d boxes: smallest bound / int a f f = %.5f at y/z = %.4f, eps = %.1e; boxes not proved: %d\n", T, C + 1, cw, at, eps, cbad);
  free(PL); free(PU); free(G); free(GM); free(y); free(t); free(q); free(r); free(w); free(au);
  return bad + cbad + wrong;
}

static double low(int M) {
  times(1e-6, 1.5);
  size_t L = NT + 1;
  double *f = arr((M + 1) * L), *F = arr((M + 1) * L), *G = arr((M + 1) * L), *A = arr(M * L), *B = arr(M * L), *GM = arr(M * L), *T = arr((size_t)M * M * M);
  for (int i = 0; i <= M; i++) for (int j = 0; j <= NT; j++) {
    double y = i / (2.0 * M), p;
    node(y, t[j], &p, &F[i * L + j], &G[i * L + j]);
    f[i * L + j] = p * y;
  }
  for (int i = 0; i < M; i++) for (int j = 0; j < NT; j++) {
    size_t o = i * L + j, u = o + L;
    A[o] = fmax(0, min2(F[o + 1] - F[o], F[u + 1] - F[u]) - MF);
    B[o] = fmax(0, min2(f[o], f[u]) * r[j] * (1 - MP));
    GM[o] = fmax(0, min2(G[o], G[u]) - MG * t[j]);
  }
#define AT(x, y, z) T[((size_t)(x) * M + (y)) * M + (z)]
  double plain = 0, phi = 0;
  for (int x = 0; x < M; x++) for (int y = 0; y <= x; y++) for (int z = 0; z <= y; z++) {
    double s = three(A + x * L, B + z * L, B + y * L, A + y * L, B + z * L, 0, GM + x * L, GM + y * L, GM + z * L);
    AT(x, y, z) = AT(x, z, y) = AT(y, x, z) = AT(y, z, x) = AT(z, x, y) = AT(z, y, x) = s;
  }
  double mid = AT(M - 1, M - 1, M - 1);
  for (int x = M - 1; x >= 0; x--) for (int y = M - 1; y >= 0; y--) for (int z = M - 1; z >= 0; z--) {
    double v = AT(x, y, z);
    plain += v;
    if (x < M - 1) v = min2(v, AT(x + 1, y, z));
    if (y < M - 1) v = min2(v, AT(x, y + 1, z));
    if (z < M - 1) v = min2(v, AT(x, y, z + 1));
    AT(x, y, z) = v;
    phi += v;
  }
  double c = (double)M * M * M;
  printf("(LOW) %d cells per direction, %d time cells: 8 int phi >= %.5f, wanted %.5f; mean of the cell bounds %.5f, middle cell %.4f\n", M, NT, phi / c * (1 - 1e-9), 4.5 * exp(-0.5) / sqrt(2 * M_PI), plain / c, mid);
  free(f); free(F); free(G); free(A); free(B); free(GM); free(T); free(t); free(q); free(r); free(w); free(au);
  return phi / c * (1 - 1e-9);
}

static void scan(void) {                                                        /* point values, midpoint-like rule in log time: no bounds */
  double bs[] = {1.0, 1.1, 1.2}, ss[] = {0.01, 0.015, 0.02, 0.025, 0.03};
  enum { N = 60, M = 24 };
  h = 0.02;
  for (int ib = 0; ib < 3; ib++) for (int is = 0; is < 5; is++) {
    b = bs[ib]; s0 = ss[is];
    times(1e-7, 1.5);
    size_t L = NT + 1;
    double *p = arr(N * L), *G = arr(N * L), *y = arr(N), *f = arr((M + 1) * L), *g = arr((M + 1) * L), F, worst = 9, phi = 0, plain = 0;
    int wy = 0, wz = 0;
    static double T[M + 1][M + 1][M + 1];
    for (int i = 0; i < N; i++) { y[i] = 0.5 * exp(-i * 0.1); for (int j = 0; j <= NT; j++) node(y[i], t[j], &p[i * L + j], &F, &G[i * L + j]); }
    for (int i = 0; i < 45; i++) for (int k = i; k < N; k++) {
      double s = 0, n = 0;
      for (int j = 0; j <= NT; j++) { double e = p[i * L + j] * p[k * L + j] * t[j]; s += e * (G[i * L + j] + G[k * L + j] - a_of(t[j])); n += e * a_of(t[j]); }
      if (s / n < worst) { worst = s / n; wz = i; wy = k; }
    }
    for (int i = 0; i <= M; i++) for (int j = 0; j <= NT; j++) { double x = i / (2.0 * M); node(x, t[j], &f[i * L + j], &F, &g[i * L + j]); f[i * L + j] *= x * sqrt(t[j] * h); }
    for (int x = M; x >= 0; x--) for (int z = M; z >= 0; z--) for (int u = M; u >= 0; u--) {
      double s = 0;
      for (int j = 0; j <= NT; j++) s += f[x * L + j] * f[z * L + j] * g[u * L + j] + f[x * L + j] * f[u * L + j] * g[z * L + j] + f[u * L + j] * f[z * L + j] * g[x * L + j];
      s *= 2;
      if (x < M && z < M && u < M) plain += s;
      if (x < M) s = min2(s, T[x + 1][z][u]);
      if (z < M) s = min2(s, T[x][z + 1][u]);
      if (u < M) s = min2(s, T[x][z][u + 1]);
      T[x][z][u] = s;
      if (x < M && z < M && u < M) phi += s;
    }
    printf("scan b=%.2f s0=%.3f: (COND) smallest value / int a f f = %.4f at y=%.4f z=%.4f; (LOW) 8 int phi about %.4f (lower corners), plain mean %.4f, middle %.4f\n", b, s0, worst, y[wy], y[wz], phi / (M * M * M), plain / (M * M * M), T[M][M][M]);
    fflush(stdout);
    free(p); free(G); free(y); free(f); free(g); free(t); free(q); free(r); free(w); free(au);
  }
}

static void controls(void) {                                                    /* the two series against each other */
  double worst = 0;
  for (double s = 0.1; s < 0.8; s += 0.05) for (int i = 0; i <= 50; i++) {
    double y = i / 100.0, p, F, I, P, G, K;
    life(y, s, 1, &p, &F, &I); life(y, s, 2, &P, &G, &K);
    double d = fmax(fabs(p / P - 1), fmax(fabs(F - G), fabs(I - K)));
    if (d > worst) worst = d;
  }
  printf("controls: images against sines, s from 0.1 to 0.75: largest difference %.1e\n", worst);
}

int main(int n, char **v) {
  clock_t start = clock();
  controls();
  if (n > 1 && !strcmp(v[1], "scan")) scan();
  else if (n > 3 && !strcmp(v[1], "prove")) {
    b = atof(v[2]); s0 = atof(v[3]);
    double delta = n > 4 ? atof(v[4]) : 0.005;
    h = n > 5 ? atof(v[5]) : 0.005;
    int M = n > 6 ? atoi(v[6]) : 128;
    if (!(b > 0 && b < 2 && s0 > 0.004 && s0 < 0.05 && delta > 0 && h > 0 && M > 1)) { printf("parameters out of range\n"); return 2; }
    printf("b = %g, s0 = %g, delta = %g, h = %g\n", b, s0, delta, h);
    int bad = cond(delta);
    fflush(stdout);
    double x = low(M);
    printf("%s\n", !bad && x > 4.5 * exp(-0.5) / sqrt(2 * M_PI) * (1 + 1e-9) ? "BOTH INEQUALITIES HOLD with these bounds: Sbar_3 > 0" : "NOT proved with these parameters");
  } else { printf("see the head of the file\n"); return 2; }
  printf("%.0f s of processor time\n", (double)(clock() - start) / CLOCKS_PER_SEC);
  return 0;
}
