/* Three Fleming-Viot particles in a wedge with opening in [al0, al1]: is the gain of
     F = E[ B_last + c (B_first - B_last) - a (B_1 - B_2)^2 + mu (1/2) log T_last ]      (two survivors, independent paths, B = log r at the exit, T = lifetime)
   positive in EVERY state?  Every function is replaced by its bounds on boxes.  Tables: with TAB=folder the certified ones of tables.py (right to 1e-8), otherwise values from the C library (test only).
   One path from radius 1 at gap g (angle to the nearer wall over the opening, g <= 1/2):
     S(u) = P(T>u),  M(u) = E[B; T>u] = E[log r_u; T>u],  Q(u) = E[B^2; T>u].  S and Q grow in g and in the opening and fall in u; |change of M| <= sqrt(dS dQ).
   Part A: both gaps >= EG, 0 <= l <= lmax (y at radius 1, z at radius e^-l). Two bounds, the better one counts: BV (each term by itself) and BVl (l kept as one variable).   Part B: y at a gap <= EG, z anywhere, all l.   Part C (by hand): l >= lmax.
   ./wide al0deg al1deg [c a mu]      cc -O3 -march=native -ffinite-math-only -fno-math-errno -o wide wide.c -lm */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#define EPS 1e-8
#define EG 2e-4
#define LMX 5
#define NM 9000
static double h = .01, X0, c, a, mu, al0, al1, Ld; static int K, ng; static double g[2000];
static double *S[2], *M[2], *Q[2]; /* [end of the opening range][gap * (K+1) + time] */
#define A(t, i, k) t[(size_t)(i) * (K + 1) + (k)]

/* ---------------- tables */
static double dig(double x) { double r = 0; while (x < 12) r -= 1 / x, x += 1; double y = 1 / (x * x); return r + log(x) - .5 / x - y * (1. / 12 - y * (1. / 120 - y * (1. / 252 - y * (1. / 240 - y / 132)))); }
static double tri(double x) { double r = 0; while (x < 12) r += 1 / (x * x), x += 1; double y = 1 / (x * x); return r + 1 / x + .5 * y + y / x * (1. / 6 - y * (1. / 30 - y * (1. / 42 - y * (1. / 30)))); }
static void radial(double nu, double z, double *R) {
  double p1 = nu / 2 + 1, b = nu + 1, lz = log(z), B = b + 1 - z, n0 = floor(fmax(0, (-B + sqrt(fmax(0, B * B - 4 * (b - p1 * z)))) / 2)); R[0] = R[1] = R[2] = 0;
  double t0 = exp(lgamma(p1 + n0) - lgamma(b + n0) - lgamma(n0 + 1) + (n0 + nu / 2) * lz - z), p0 = dig(p1 + n0), q0 = tri(p1 + n0);
  for (int dir = 1; dir >= -1; dir -= 2) { double n = n0, t = t0, p = p0, q = q0;
    if (dir < 0) { if (n < 1) break; t *= (b + n - 1) * n / ((p1 + n - 1) * z); n -= 1; p -= 1 / (p1 + n); q += 1 / ((p1 + n) * (p1 + n)); }
    while (1) { double w = .5 * (p - lz); R[0] += t; R[1] += t * w; R[2] += t * (w * w + .25 * q); if (t < 1e-18 * R[0] || t < 1e-300) break;
      if (dir > 0) { p += 1 / (p1 + n); q -= 1 / ((p1 + n) * (p1 + n)); t *= (p1 + n) * z / ((b + n) * (n + 1)); n += 1; }
      else { if (n < 1) break; t *= (b + n - 1) * n / ((p1 + n - 1) * z); n -= 1; p -= 1 / (p1 + n); q += 1 / ((p1 + n) * (p1 + n)); } } }
}
static void fill(int e, double al) {
  double D = al < M_PI ? sin(al / 2) : 1, us = fmin(D * D / 200, 1. / 2200); static double sn[200][2000]; int nm = 0;
  for (int m = 1; m < 400; m += 2, nm++) for (int i = 0; i < ng; i++) sn[nm][i] = 4 / (m * M_PI) * sin(m * M_PI * g[i]);
  for (int k = 0; k <= K; k++) { double u = exp(X0 + k * h);
    if (u < us) for (int i = 0; i < ng; i++) { double th = g[i] * al, d = sin(fmin(th, M_PI / 2)), q = al * al * g[i] * (1 - g[i]);
        if (d > .8) { A(S[e], i, k) = 1; A(M[e], i, k) = 0; A(Q[e], i, k) = q; continue; }
        double s = cos(th), L = log(s), y2 = d * d / (2 * u), F = erfc(sqrt(y2)), ex = d * exp(-y2) / sqrt(2 * M_PI), r = sqrt(u), E1 = 2 * r * ex - d * d * F, E2 = (u * r * ex - d * d / 2 * E1) * 2 / 3, s2 = s * s;
        double a1 = -E1 / (2 * s2) - .75 * E2 / (s2 * s2), a2 = E1 / s2 + 2.75 * E2 / (s2 * s2); A(S[e], i, k) = 1 - F; A(M[e], i, k) = -(L * F + a1); A(Q[e], i, k) = q - (L * L * F + 2 * L * a1 + a2); }
    else { for (int i = 0; i < ng; i++) A(S[e], i, k) = A(M[e], i, k) = A(Q[e], i, k) = 0;
      for (int j = 0, m = 1; j < 200; j++, m += 2) { double R[3]; radial(m * M_PI / al, 1 / (2 * u), R); double x = 2 * al * al / (m * m * M_PI * M_PI) * R[0] + R[2];
        for (int i = 0; i < ng; i++) A(S[e], i, k) += sn[j][i] * R[0], A(M[e], i, k) += sn[j][i] * R[1], A(Q[e], i, k) += sn[j][i] * x;
        if (R[0] + fabs(R[1]) + R[2] < 1e-13) break; } } }
}
/* certified tables of tables.py: every number is right to 1e-8 = EPS.  The largest difference from the tables of this program is printed. */
static void load(int e, double deg) {
  char nm[500]; int A0 = (int)floor(deg * 1000 + .5); int64_t H[8]; snprintf(nm, sizeof nm, "%s/%d.bin", getenv("TAB"), A0); FILE *f = fopen(nm, "rb"); if (!f || fread(H, 8, 8, f) != 8) { fprintf(stderr, "no table %s\n", nm); exit(1); }
  int kk = (int)floor(X0 * 100 + .5), n = (int)(H[4] - H[3] + 1), off = kk - (int)H[3]; if (H[0] != 20261218 || H[1] != A0 || H[2] != ng || H[5] != 100 || h != .01 || off < 0 || off + K >= n) { fprintf(stderr, "table %s does not fit\n", nm); exit(1); }
  double *b = malloc(sizeof(double) * n), big[3] = {0}; double *gg = malloc(sizeof(double) * ng); if (fread(gg, 8, ng, f) != (size_t)ng) exit(1); for (int i = 0; i < ng; i++) if (fabs(gg[i] - g[i]) > 1e-15) { fprintf(stderr, "gaps differ\n"); exit(1); }
  for (int t = 0; t < 3; t++) { double *T = t == 0 ? S[e] : t == 1 ? M[e] : Q[e]; for (int i = 0; i < ng; i++) { if (fread(b, 8, n, f) != (size_t)n) { fprintf(stderr, "table too short\n"); exit(1); } for (int k = 0; k <= K; k++) { double d = fabs(b[off + k] - A(T, i, k)); if (d > big[t]) big[t] = d; A(T, i, k) = b[off + k]; } } }
  fclose(f); free(b); free(gg); printf("certified table %s; largest difference from own values: S %.1e M %.1e Q %.1e\n", nm, big[0], big[1], big[2]);
}
/* ---------------- bounds of one path on a box, on time cells [i, i+1] of q steps, i = 0..n; time index of the node i: k0 + i q (may be negative or beyond K) */
typedef struct { double sl[NM], su[NM], ml[NM], mu[NM], qu[NM], ql; int n; } Path; /* sl, su at the nodes; ml, mu, qu on the cells */
static double look(const double *t, int k, double early) { return k < 0 ? early : k > K ? 0 : t[k]; }
static void path(Path *p, int g0, int g1, int j0, int j1, int k0, int q, int n) { /* gap in [g[g0], g[g1]] ; radius e^-l, l = j h/2, j in [j0, j1] */
  const double *s0 = &A(S[0], g0, 0), *s1 = &A(S[1], g1, 0), *m0 = &A(M[0], g0, 0), *m1 = &A(M[1], g1, 0), *q0 = &A(Q[0], g0, 0), *q1 = &A(Q[1], g1, 0);
  double qq0 = al0 * al0 * g[g0] * (1 - g[g0]), qq1 = al1 * al1 * g[g1] * (1 - g[g1]); p->n = n; p->ql = qq0;
  for (int i = 0; i <= n; i++) { int k = k0 + i * q; p->sl[i] = i == n ? 0 : fmax(0, look(s0, k + j1, s0[0]) - EPS); p->su[i] = i == 0 ? 1 : fmin(1, look(s1, k + j0, 1) + EPS); if (k + j0 > K) p->su[i] = s1[K] + EPS; }
  for (int i = 0; i < n; i++) { int ka = i == 0 ? -1 : k0 + i * q + j0, kb = k0 + (i + 1) * q + j1; int inf = i == n - 1;
    double ql = inf ? 0 : kb < 0 ? q0[0] : kb > K ? 0 : q0[kb], qu = ka < 0 ? qq1 : ka > K ? q1[K] : q1[ka], ma = inf || kb > K ? 0 : kb < 0 ? m0[0] : m0[kb], mb = ka < 0 ? 0 : ka > K ? m1[K] : m1[ka];
    double e = sqrt(fmax(0, (p->su[i] - p->sl[i + 1]) * (qu - ql + 2 * EPS))) + EPS; p->ml[i] = fmax(ma, mb) - e; p->mu[i] = fmin(ma, mb) + e; p->qu[i] = qu + EPS; }
}
static inline double lo2(double xl, double xu, double yl, double yu) { double p = xl * yl, q = xl * yu, r = xu * yl, s = xu * yu; double m = p < q ? p : q, n = r < s ? r : s; return m < n ? m : n; }
/* gain without F_T >= A0 + A1 l + A2 l^2 for l in [l0, l1] when quad = 1 (then the laws do not depend on l and the three numbers are bounds one by one); else one number in r[0] */
static double gl[2][NM];
static double sum(const double *G, const Path *d) { double t = 0, prev = 0; for (int i = 0; i < d->n; i++) { double D = prev - G[i], f = !i ? 0 : D > 0 ? 1 - d->su[i] : 1 - d->sl[i]; t += D * f; prev = G[i]; } return t + prev; } /* cell 0 begins at time 0, where F = 0 */
static double BV(const Path *y, const Path *z, double l0, double l1) {
  double *Gy = gl[0], *Gz = gl[1], w1 = 1 - 3 * c, l2 = l0 * l0; int n = y->n; /* a l^2 (1 - int S_y S_z d(F_y + F_z)) with the bracket >= 0, so l0^2 may be used in both places */
  for (int i = 0; i < n; i++) {
    double Syl = y->sl[i + 1], Syu = y->su[i], Szl = z->sl[i + 1], Szu = z->su[i], yl = y->ml[i], yu = y->mu[i], zl = z->ml[i], zu = z->mu[i], Qy = y->qu[i], Qz = z->qu[i];
    double wyl = c + w1 * (1 - Syu), wyu = c + w1 * (1 - Syl), wzl = c + w1 * (1 - Szu), wzu = c + w1 * (1 - Szl), bl = wyl + wzl - 1 + 2 * c, bu = wyu + wzu - 1 + 2 * c;
    double Zl = zl - l1 * Szu, Zu = zu - l0 * Szl;
    double gz = lo2(yl, yu, bl, bu) + lo2(Zl, Zu, wyl, wyu), gy = lo2(Zl, Zu, bl, bu) + lo2(yl, yu, wzl, wzu) + c * l0;
    double C = l2 * Syu * Szu + Qy * Szu + Syu * Qz - 2 * lo2(yl, yu, zl, zu) - 2 * (zl < 0 ? l1 * Syu : l0 * Syl) * zl + 2 * (yu > 0 ? l1 * Szu : l0 * Szl) * yu;
    double y2 = yl > 0 ? yl * yl : yu < 0 ? yu * yu : 0, z2 = zl > 0 ? zl * zl : zu < 0 ? zu * zu : 0;
    Gz[i] = gz - a * (C + Qy * Syu - y2); Gy[i] = gy - a * (C + Qz * Szu - z2); }
  return a * (l2 + y->ql + z->ql) + sum(Gz, z) + sum(Gy, y);
}
/* int phi(S_o) dF_d for a decreasing phi >= 0 of the other path: grows with S_o and falls with S_d. up = 1: upper bound, 0: lower bound. pw: 1 S, 2 S^2, 3 1-(1-S)^2 */
static double mono(const Path *o, const Path *d, int pw, int up) { double t = 0; int n = d->n; const double *D = up ? d->sl : d->su, *O = up ? o->su : o->sl + 1;
  for (int i = 0; i < n; i++) { double x = O[i], f = pw == 1 ? x : pw == 2 ? x * x : x * (2 - x); t += f * ((i ? D[i] : 1) - D[i + 1]); } return t; } /* D = 1 before node 0: no mass is lost */
static void BVq(const Path *y, const Path *z, double *r) { /* laws of y (near the wall) and z do not depend on l; b_y = 0, b_z = -l, any sign of l: gain without F_T >= r0 + A1 l + r3 l^2 with A1 in [r1, r2] */
  static double G0[2][NM], Gp[2][NM], Gm[2][NM]; double w1 = 1 - 3 * c; int n = y->n;
  for (int i = 0; i < n; i++) {
    double Syl = y->sl[i + 1], Syu = y->su[i], Szl = z->sl[i + 1], Szu = z->su[i], yl = y->ml[i], yu = y->mu[i], zl = z->ml[i], zu = z->mu[i], Qy = y->qu[i], Qz = z->qu[i];
    double wyl = c + w1 * (1 - Syu), wyu = c + w1 * (1 - Syl), wzl = c + w1 * (1 - Szu), wzu = c + w1 * (1 - Szl), bl = wyl + wzl - 1 + 2 * c, bu = wyu + wzu - 1 + 2 * c;
    double y2 = yl > 0 ? yl * yl : yu < 0 ? yu * yu : 0, z2 = zl > 0 ? zl * zl : zu < 0 ? zu * zu : 0, C = Qy * Szu + Syu * Qz - 2 * lo2(yl, yu, zl, zu);
    G0[1][i] = lo2(yl, yu, bl, bu) + lo2(zl, zu, wyl, wyu) - a * (C + Qy * Syu - y2); G0[0][i] = lo2(zl, zu, bl, bu) + lo2(yl, yu, wzl, wzu) - a * (C + Qz * Szu - z2);
    /* 2 a (S_y M_z - M_y S_z): lower bound, and minus the upper bound */
    Gp[0][i] = Gp[1][i] = 2 * a * (lo2(Syl, Syu, zl, zu) + lo2(Szl, Szu, -yu, -yl)); Gm[0][i] = Gm[1][i] = 2 * a * (lo2(Syl, Syu, -zu, -zl) + lo2(Szl, Szu, yl, yu)); }
  /* pi = P(T_z > T_y), P2 = P(two copies of z outlive y), A = P(z outlives two copies of y) = 1 - int (1 - F_y^2) dF_z, R2 = P(two copies of y outlive z); D0 = (P2 - A)/2, slope D = (1 - 3c) D0 + c (1/2 - pi), P(same family) = (P2 + R2)/2 */
  double pl = mono(z, y, 1, 0), pu = mono(z, y, 1, 1), Pl = mono(z, y, 2, 0), Pu = mono(z, y, 2, 1), Al = 1 - mono(y, z, 3, 1), Au = 1 - mono(y, z, 3, 0), Rl = mono(y, z, 2, 0);
  double Dl = w1 * .5 * (Pl - Au) + c * (.5 - pu), Du = w1 * .5 * (Pu - Al) + c * (.5 - pl);
  r[0] = a * (y->ql + z->ql) + sum(G0[1], z) + sum(G0[0], y); r[1] = Dl + sum(Gp[1], z) + sum(Gp[0], y); r[2] = Du - (sum(Gm[1], z) + sum(Gm[0], y)); r[3] = a * .5 * (Pl + Rl);
}
static double ker[LMX + 1][NM];
static double T3(const Path *y, const Path *z, int L) { /* lower bound of the gain of F_T; the time cells have 2^L steps */
  int n = y->n; double H = h * (1 << L), e = 0; static double cy[NM], cz[NM];
  for (int i = 1; i < n - 1; i++) e += H * (1 - y->su[i]) * (1 - z->su[i]) * .5 * (y->sl[i + 1] + z->sl[i + 1]);
  for (int i = 0; i < n; i++) { double Fy = 1 - y->su[i], Fz = 1 - z->su[i], ay = 1 - y->sl[i + 2 < n ? i + 2 : n] - Fy, az = 1 - z->sl[i + 2 < n ? i + 2 : n] - Fz, m = ay < az ? ay : az, sq = .75 * Ld * Ld * H * H, x = fmin(sq, H * Ld * (.5 * ay + m)), w = fmin(sq, H * Ld * (.5 * az + m)); /* int_0^H x dx/(e^x - 1) <= H, int_0^H x^2 dx/(e^x - 1) <= H^2/2 */
    /* cell 0 is (0, node 1]: the same bounds hold there */
    double sx = 0, sw = 0; const double *kk = ker[L]; int j, end = n - i - 1; if (end > (int)(17 / H)) end = (int)(17 / H);
    for (j = 2; j < end; j++) { double Y = 1 - y->sl[i + j + 1] - Fy, Z = 1 - z->sl[i + j + 1] - Fz, r = kk[j - 1]; sx += r * Y * (.5 * Y + Z); sw += r * Z * (.5 * Z + Y); }
    double tail = -log(-expm1(-(fmax(1, j - 1)) * H)), Y = 1 - Fy, Z = 1 - Fz; cz[i] = x + sx + tail * Y * (.5 * Y + Z); cy[i] = w + sw + tail * Z * (.5 * Z + Y); }
  double cc = 0; for (int s = 0; s < 2; s++) { const Path *d = s ? z : y; double *C = s ? cz : cy, p = 0; for (int i = 0; i < n; i++) { double D = p - C[i]; cc += D * (D > 0 ? 1 - d->sl[i] : 1 - d->su[i]); p = C[i]; } cc += p; }
  return .5 * (e - cc);
}
/* the same bounds of the laws as in BV, but l is kept as one variable: min of r0 + r1 l + r3 l^2 over [l0, l1], l0 >= 0 */
static double BVl(const Path *y, const Path *z, double l0, double l1) { double r[4]; BVq(y, z, r); double p = r[3] > 0 ? -r[1] / (2 * r[3]) : (r[1] > 0 ? l0 : l1); if (p < l0) p = l0; if (p > l1) p = l1; return r[0] + p * (r[1] + r[3] * p); }
static long usedl;
/* ---------------- part A */
static long boxes, tcalls, fails; static double least = 9; static int early[2000], late[2000]; static double worst[6];
static Path py, pz;
static int range(int gy0, int gz0, int gy1, int gz1, int j0, int j1, int q, int *k0) { /* from the first death to the last relevant time */
  int b = early[gy0] < early[gz0] - j1 ? early[gy0] : early[gz0] - j1, e = late[gy1] > late[gz1] - j0 ? late[gy1] : late[gz1] - j0; int n = (e - b + q - 1) / q + 1; *k0 = b; if (n >= NM - 2) { fprintf(stderr, "too long %d\n", n); exit(1); } return n; }
static int check(int gy, int gz, int L, int j0, int wj, double T) { /* gaps [gy, gy + 2^L] etc., l in [j0, j0 + wj] h/2 */
  int w = 1 << L, k0, n = range(gy, gz, gy + w, gz + w, j0, j0 + wj, w, &k0); boxes++;
  path(&py, gy, gy + w, 0, 0, k0, w, n); path(&pz, gz, gz + w, j0, j0 + wj, k0, w, n); double b = BV(&py, &pz, j0 * h / 2, (j0 + wj) * h / 2), v = b + mu * T; if (v < 1e-6) { double b2 = BVl(&py, &pz, j0 * h / 2, (j0 + wj) * h / 2); if (b2 > b) b = b2, v = b + mu * T, usedl++; }
  if (v < 1e-6 && b + mu * .4 > 0) { int Lt = L > 1 ? L - 1 : L > 0 ? 0 : 0; if (Lt != L) { int m = range(gy, gz, gy + w, gz + w, j0, j0 + wj, 1 << Lt, &k0); path(&py, gy, gy + w, 0, 0, k0, 1 << Lt, m); path(&pz, gz, gz + w, j0, j0 + wj, k0, 1 << Lt, m); } double t = T3(&py, &pz, Lt); tcalls++; if (t > T) T = t; v = b + mu * T; }
  if (v > 1e-6) { if (v < least) least = v; return 0; }
  if (L == 0 && wj == 1) { fails++; if (fails < 6) printf("   FAIL gaps %.5f-%.5f, %.5f-%.5f, l %.4f-%.4f: BV %.5f T %.5f sum %.5f\n", g[gy], g[gy + w], g[gz], g[gz + w], j0 * h / 2, (j0 + wj) * h / 2, b, T, v); return 1; }
  int bad = 0, w2 = L ? w / 2 : w, L2 = L ? L - 1 : 0; for (int i = 0; i < (L ? 2 : 1); i++) for (int k = 0; k < (L ? 2 : 1); k++) for (int j = 0; j < (wj > 1 ? 2 : 1); j++) { bad += check(gy + i * w2, gz + k * w2, L2, j0 + j * (wj / 2), wj > 1 ? wj / 2 : 1, T); if (fails > 50) return bad; }
  return bad;
}
/* ---------------- part B: y near a wall */
static void wall(Path *p, double d0, double d1, double e, double m, double qb, int k0, int q, int n, int above) { /* distance in [d0, d1] (z at radius 1); d1 = infinity allowed */
  p->n = n; p->ql = 0; for (int i = 0; i <= n; i++) { double u = exp(X0 + (k0 + i * q) * h); p->sl[i] = i == n ? 0 : fmax(0, erf(d0 / sqrt(2 * u)) - e - EPS); p->su[i] = i == 0 ? 1 : fmin(1, erf(d1 / sqrt(2 * u)) + (above ? e : 0) + EPS); if (i < n) p->ml[i] = -m, p->mu[i] = m, p->qu[i] = qb; } }
static double eB, mB, qB, lowB, Tfar; static long nB, badB, tB; static int above; static clock_t t0;
static int checkB(int gz, int L, double x0, double x1, double T) { /* gap of z in [g[gz], g[gz + 2^L]], log(distance of y) in [x0, x1]; x0 < -99: from 0, x1 > 99: to infinity */
  int w = 1 << L, q = L > 1 ? 1 << (L - 1) : 1, e = late[gz + w], ky = (int)floor((2 * fmax(x0, x1 - 6) - log(40) - X0) / h), k0 = ky < early[gz] ? ky : early[gz], ey = (int)ceil((2 * (x1 > 99 ? x0 : x1) + 11 - X0) / h), n; if (ey > e) e = ey; n = (e - k0) / q + 2; nB++; if (n >= NM - 2) { fprintf(stderr, "too long B\n"); exit(1); }
  double d0 = x0 < -99 ? 0 : exp(x0), d1 = x1 > 99 ? 1e30 : exp(x1), r[4]; path(&pz, gz, gz + w, 0, 0, k0, q, n); wall(&py, d0, d1, eB, mB, qB, k0, q, n, above); BVq(&py, &pz, r);
  double v0 = -9, v, lm = d0 > 0 ? log(d0 / sin(EG * al1)) : -1e9; /* l = log(radius of y / radius of z) >= lm */
  if (r[3] > 0) { double p = -r[1] / (2 * r[3]); if (p < fmax(lm, 0)) p = fmax(lm, 0); v0 = r[0] + p * (r[1] + r[3] * p); if (lm < 0) { p = -r[2] / (2 * r[3]); if (p > 0) p = 0; if (p < lm) p = lm; double w0 = r[0] + p * (r[2] + r[3] * p); if (w0 < v0) v0 = w0; } } if (x1 > 99 && 2 * x0 - log(60) - (X0 + late[gz + w] * h) > 4) T = Tfar; v = v0 + mu * T; if (v < 1e-6 && v0 + mu * .5 > 0) { double t = T3(&py, &pz, L > 1 ? L - 1 : 0); tB++; if (t > T) T = t; v = v0 + mu * T; }
  if (v > 1e-6) { if (v < lowB) lowB = v; return 0; }
  int fin = x0 < -99 || x1 > 99; if (L == 0) { badB++; if (badB < 6) printf("   part B FAIL gap %.5f-%.5f, distance of y %.3g-%.3g (z: %.3g): A0 %.5f T %.5f A1 %.5f %.5f A2 %.5f -> %.5f\n", g[gz], g[gz + w], d0, d1, sin(fmin(M_PI / 2, g[gz] * al0)), r[0], T, r[1], r[2], r[3], v); return 1; }
  int bad = 0; for (int i = 0; i < 2; i++) for (int k = 0; k < (fin ? 1 : 2); k++) { double xm = (x0 + x1) / 2; bad += checkB(gz + i * w / 2, L - 1, k ? xm : x0, fin || k ? x1 : xm, T); if (badB > 20) return bad; } return bad;
}
/* y at distance 1 from its wall, z dead before u0 = exp(-4)/60 except with chance 1e-4: lower bound for the gain of F_T (z else unknown) */
static double far(void) { int q = 2, k0 = (int)floor((log(1. / 60) - 14 - X0) / h), kz = (int)ceil((log(1. / 60) - 4 - X0) / h), n = (int)((-X0 + 22 - k0 * h) / (q * h)); wall(&py, 1, 1, eB, mB, qB, k0, q, n, above);
  pz.n = n; for (int i = 0; i <= n; i++) { pz.sl[i] = 0; pz.su[i] = k0 + i * q < kz ? 1 : 1e-4 + EPS; } return T3(&py, &pz, 1); }
/* both gaps <= EG: distance of z is 1, of y in [exp(x0), exp(x1)], x1 <= 0 (else exchange them); every l */
static int checkW(double x0, double x1, int L, double *worstv) { int q = 1 << L; double d0 = x0 < -99 ? 0 : exp(x0), d1 = exp(x1), r[4]; double lo = fmax(x0, x1 - 6); int k0 = (int)floor((2 * lo - log(40) - X0) / h), n = (int)((18 - X0 - k0 * h) / (q * h)) + 2; nB++; if (n >= NM - 2) { fprintf(stderr, "too long W %d\n", n); exit(1); }
  wall(&pz, 1, 1, eB, mB, qB, k0, q, n, above); wall(&py, d0, d1, eB, mB, qB, k0, q, n, above); BVq(&py, &pz, r); double v = -9; if (r[3] > 0) { double p = fmax(0, -r[1] / (2 * r[3])), w = fmin(0, -r[2] / (2 * r[3])); v = fmin(r[0] + p * (r[1] + r[3] * p), r[0] + w * (r[2] + r[3] * w)); } v += mu * T3(&py, &pz, L); tB++;
  if (v > 1e-6) { if (v < *worstv) *worstv = v; return 0; } if (x1 - x0 < .02 || (x0 < -99 && L == 0)) { badB++; printf("   part W FAIL ratio %.4f-%.4f: %.5f (A0 %.5f A1 %.5f %.5f A2 %.5f)\n", d0, d1, v, r[0], r[1], r[2], r[3]); return 1; }
  if (x0 < -99) return checkW(x0, x1, L - 1, worstv); double xm = (x0 + x1) / 2; int l2 = L ? L - 1 : 0; return checkW(x0, xm, l2, worstv) + checkW(xm, x1, l2, worstv); }
int main(int nv, char **v) {
  if (nv < 3) return 1; al0 = atof(v[1]) * M_PI / 180; al1 = atof(v[2]) * M_PI / 180; t0 = clock();
  if (nv > 5) c = atof(v[3]), a = atof(v[4]), mu = atof(v[5]); else { c = .032; a = .03; mu = .43 * al0 * al0; }
  Ld = al1 <= M_PI ? .4840 : .75; X0 = floor(100 * log(pow(sin(EG * al0), 2) / 70)) / 100; double X1 = 26 * al1 / M_PI + 6; if (X1 < 9) X1 = 9; K = (int)floor((X1 - X0) / h);
  /* gaps: ratio exp(1/64) from EG to .16, then steps .0025 (rounded) to .5; the number of cells is a multiple of 32 in both parts */
  int low = 32 * (int)ceil(log(.16 / EG) * 64 / 32), up = 32 * 4; ng = 0; for (int i = low; i > 0; i--) g[ng++] = .16 * exp(-i / 64.); for (int i = 0; i <= up; i++) g[ng++] = .16 + .34 * i / up;
  for (int e = 0; e < 2; e++) { S[e] = malloc(sizeof(double) * ng * (K + 1)); M[e] = malloc(sizeof(double) * ng * (K + 1)); Q[e] = malloc(sizeof(double) * ng * (K + 1)); fill(e, e ? al1 : al0); if (getenv("TAB")) load(e, atof(v[1 + e])); }
  for (int L = 0; L <= LMX; L++) for (int i = 1; i < NM; i++) { double H = h * (1 << L); ker[L][i] = i * H > 40 ? 0 : log(expm1(-(i + 1) * H) / expm1(-i * H)); }
  for (int i = 0; i < ng; i++) { int k = 0; while (k < K && 1 - A(S[1], i, k + 1) < 1e-9) k++; early[i] = k; k = K; while (k > 0 && A(S[1], i, k - 1) < 1e-4) k--; late[i] = k; }
  printf("opening %.4f to %.4f, c %.4f a %.4f mu %.5f; %d gaps from %.2e, %d times; tables %.1f s\n", al0 * 180 / M_PI, al1 * 180 / M_PI, c, a, mu, ng, g[0], K, (double)(clock() - t0) / CLOCKS_PER_SEC); fflush(stdout);
  /* part C: l from which the crude bound is enough: a l^2/3 - ((1 - 3c)/8 + c/2 + 8 a m) l - (4 m + a (6 q + 4 m^2) + mu t0), m = al/2, q = al^2/4 */
  double m = al1 / 2, q = al1 * al1 / 4, A2 = a / 3, A1 = (1 - 3 * c) / 8 + c / 2 + 8 * a * m, A0 = 4 * m + a * (6 * q + 4 * m * m) + mu, lmax = (A1 + sqrt(A1 * A1 + 4 * A2 * A0)) / (2 * A2);
  if (nv > 8) { int gy = 0, gz = 0, j0 = (int)(atof(v[8]) * 2 / h + .5), k0; while (gy < ng - 1 && g[gy] < atof(v[6]) - 1e-9) gy++; while (gz < ng - 1 && g[gz] < atof(v[7]) - 1e-9) gz++;
    int w = gy == ng - 1 || gz == ng - 1 ? 0 : 1, n = range(gy, gz, gy + w, gz + w, j0, j0 + 1, 1, &k0); path(&py, gy, gy + w, 0, 0, k0, 1, n); path(&pz, gz, gz + w, j0, j0 + 1, k0, 1, n);
    printf("gaps %.5f %.5f (width %d), l %.4f: BV >= %.5f, T >= %.5f\n", g[gy], g[gz], w, j0 * h / 2, BV(&py, &pz, j0 * h / 2, (j0 + 1) * h / 2), T3(&py, &pz, 0)); printf("with l explicit: BV >= %.5f\n", BVl(&py, &pz, j0 * h / 2, (j0 + 1) * h / 2)); return 0; }
  /* part B */
  { double d = sin(EG * al1), R0 = al0 < M_PI / 2 ? .999 * sin(al0) : .999; above = al1 > M_PI; eB = 4 / M_PI * d / R0 + 1e-9; mB = 1 / (1 - R0 / 2) * d / M_PI * log(1 + R0 * R0 / (4 * d * d)) + 1.01 * al1 * EG * sqrt(8 / M_PI * al1 / R0) + d * d; qB = al1 * al1 * EG; lowB = 9; Tfar = far();
    { double wv = 9; int b = checkW(-100, -7, 2, &wv); for (int i = -14; i < 0; i++) b += checkW(i * .5, (i + 1) * .5, 2, &wv); printf("part W (both gaps <= %.1e): %ld boxes, not proved %d, smallest accepted %.2e; y far away: gain of F_T >= %.4f\n", EG, nB, b, wv, Tfar); }
    double W = 32 / 64.; for (int i = 0; i + 32 < ng; i += 32) { double lz = log(sin(fmin(M_PI / 2, g[i] * al0))), hi = (X0 + late[i + 32] * h + log(60) + 4) / 2 + .5; if (hi < lz + 4) hi = lz + 4; int n0 = (int)ceil((lz - 6) / W), n1 = (int)ceil(hi / W);
      checkB(i, LMX, -100, n0 * W, -9); for (int s = n0; s < n1; s++) checkB(i, LMX, s * W, (s + 1) * W, -9); checkB(i, LMX, n1 * W, 100, -9); if (badB > 20) break; }
    printf("part B: e %.2e m %.2e; %ld boxes, %ld times F_T, not proved %ld, smallest accepted %.2e; %.1f s\n", eB, mB, nB, tB, badB, lowB, (double)(clock() - t0) / CLOCKS_PER_SEC); fflush(stdout); }
  if (getenv("ONLYB")) return 0;
  /* part A */
  int jmax = (int)ceil(lmax * 2 / h), R = 1 << LMX; for (int j0 = 0; j0 < jmax && fails <= 50;) { int wj = R; double l = j0 * h / 2; if (l >= 1.27) wj = 2 * R; if (l >= 2.5) wj = 4 * R; if (l >= 5) wj = 8 * R; while (j0 % wj) wj /= 2;
    for (int i = 0; i + R < ng; i += R) for (int k = 0; k + R < ng; k += R) if (fails <= 50) check(i, k, LMX, j0, wj, -9);
    if (j0 % 64 == 0 && getenv("SHOW")) { printf("   l %.2f: %ld boxes, %ld T, fails %ld, %.0f s\n", l, boxes, tcalls, fails, (double)(clock() - t0) / CLOCKS_PER_SEC); fflush(stdout); } j0 += wj; }
  printf("l explicit was better %ld times\n", usedl); printf("part A: l up to %.2f, %ld boxes, %ld times F_T, not proved %ld, smallest accepted %.2e; %.0f s\n", lmax, boxes, tcalls, fails, least, (double)(clock() - t0) / CLOCKS_PER_SEC);
}
