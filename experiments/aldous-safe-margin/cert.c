/* Supersolution for the safe margin, first program.  All roundings of the method
   go UP, with one exception: free areas xi > 80 are ignored (XT below; the bound is in
   section 7.1 of the proof).  The rounding of the machine is only estimated there.

   f(v,A), nondecreasing in both, f >= 1.  Needed for every (v,A): either
     (cap)   f(v,A) >= exp(A - A') f(v,A') for some A' < A       (forget), or
     (game)  f(v,A) >= sup over blocked sets of area A of
             E[ U^(-beta/2) f( (v + r cos t) sqrt U, U (A + xi) ) ; r < v ].
   Grid: v_i = V0 q^i, A_j = A0 q^(2j), q = exp(DL).  f = F[i][j] on the cell
   (v_{i-1}, v_i] x (A_{j-1}, A_j] (index 0 reaches down to 0); outside
   v <= V_max, A <= A_max:  f = fs(v,A) = K (v^2 + 9) (1 + (A/4)^4).
   With w = sqrt U the products v_i w and A_j w^2 stay on the diagonal, so
     g[i][j] = int_0^1 2 w^(1-beta) f(v_i w, A_j w^2) dw
             = W0 F[i][j] + rho g[i-1][j-1]     exactly for a step function.
   ETA: room for curved seeds, the new height is at most (1+ETA) v + r cos t.
   Both options are monotone in (v,A), so checking the upper corner of each cell
   is enough.  Game at a corner: V_k(a) = best value from free area xi_k on when
   the area a is already blocked; V is nonincreasing in a (block a whole ring).

   usage: cert BETA K ITER                                              */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <omp.h>
#ifndef DL
#define DL 0.025
#endif
#ifndef NX
#define NX 80
#endif
#ifndef NR
#define NR 100
#endif
#ifndef NH
#define NH 64              /* angle cells per half circle side: 2*NH in [0,pi] */
#endif
#ifndef JMAX
#define JMAX 800
#endif
#ifndef ETA
#define ETA 0.002
#endif
#ifndef JM
#define JM 400          /* blocked-area cells per unit of area, at most JMAX */
#endif
#define V0 0.05
#define VTOP 16.0
#define A0 0.02
#define ATOP 24.0
#define XM 14.0
#define XT 80
#define EPS 1e-9
#define MV 1200
#define MB 1200
static double F[MV][MB], G[MV][MB], N[MV][MB];
static int nv, nb, nvx, nbx, nl, ell[400];
static double beta, K, W0, rho;

static double vv(int i) { return V0 * exp(DL * i); }
static double aa(int j) { return A0 * exp(2 * DL * j); }
static int iv(double y) { if (y <= V0) return 0; int i = (int)ceil(log(y / V0) / DL + EPS); return i; }
static int ib(double A) { if (A <= A0) return 0; int j = (int)ceil(log(A / A0) / (2 * DL) + EPS); return j; }
static double fs(double v, double A) { double u = A / 4; return K * (v * v + 9) * (1 + u * u * u * u); }

static void makeG(void) {
  for (int i = 0; i < nvx; i++) for (int j = 0; j < nbx; j++) {
    double f = (i < nv && j < nb) ? F[i][j] : fs(vv(i), aa(j));
    if (i == 0 && j == 0) G[0][0] = f * 2 / (2 - beta);
    else G[i][j] = W0 * f + rho * G[i ? i - 1 : 0][j ? j - 1 : 0];
  }
}

static double game(int i, int j, const double *Hu, const double *Hd) {
  double v = vv(i), A = aa(j), pv = M_PI * v * v;
  double top = pv < XM ? pv : XM;
  int J = (int)ceil(A * JM); if (J < 40) J = 40; if (J > JMAX) J = JMAX;
  double del = A / J;
  static __thread double V[JMAX + 1], W[JMAX + 1], ci[JMAX + 1], cf[JMAX + 1];
  static __thread int cl[JMAX + 1], ru[JMAX + 1], rd[JMAX + 1];
  double tail = 0;
  if (pv > XM) {
    int i2 = iv((2 + ETA) * v);
    for (int x = XT - 1; x >= (int)XM; x--)
      if (x < pv) tail += (exp(-(double)x) - exp(-(double)x - 1)) * G[i2][ib(A + x + 1)];
  }
  for (int e = 0; e <= J; e++) V[e] = (XM + e * del < pv) ? tail : 0;
  for (int k = NX - 1; k >= 0; k--) {
    double x0 = top * pow((double)k / NX, 1.5), x1 = top * pow((double)(k + 1) / NX, 1.5);
    double m = exp(-x0) - exp(-x1), om = -expm1(-(x1 - x0));
    int b = ib(A + x1);
    const double *hu = Hu + (size_t)b * (NR + 1) * (NH + 1), *hd = Hd + (size_t)b * (NR + 1) * (NH + 1);
    for (int n = 0; n <= J; n++) {
      double c = 1 / (1 + n * del / om) * (1 - 1e-14), p = c * 2 * NH;
      int l = (int)p; if (l > 2 * NH - 1) l = 2 * NH - 1;
      cl[n] = l; cf[n] = p - l; ci[n] = 1 / c;
      double r1 = sqrt((x1 + n * del) / M_PI) / v * NR + EPS, r0 = sqrt((x0 + n * del) / M_PI) / v * NR - EPS;
      ru[n] = r1 >= NR ? NR : (int)ceil(r1);
      rd[n] = r0 <= 0 ? 0 : (r0 >= NR ? NR : (int)floor(r0));
    }
    for (int e = 0; e <= J; e++) {
      if (x0 + e * del >= pv) { W[e] = 0; continue; }
      double best = 0;
      const double *d = hd + (size_t)rd[e] * (NH + 1);
      for (int s = 0; s < nl; s++) {
        int lo = e + ell[s], hi = e + ell[s + 1];
        if (lo > J) break;
        if (hi > J) hi = J;
        int n = hi - e, l = cl[n];
        const double *u = hu + (size_t)ru[hi] * (NH + 1);
        double h = l < NH ? u[l] + cf[n] * (u[l + 1] - u[l])
                          : u[NH] + d[l - NH] + cf[n] * (d[l - NH + 1] - d[l - NH]);
        double val = m * h * ci[n] + V[lo];
        if (val > best) best = val;
      }
      W[e] = best;
    }
    memcpy(V, W, (J + 1) * sizeof(double));
  }
  return V[0];
}

/* one pass; N = max(1, min(cap, game)).  Returns max of N/F. */
static double pass(void) {
  makeG();
#pragma omp parallel
  {
    size_t sz = (size_t)nbx * (NR + 1) * (NH + 1);
    double *Hu = malloc(sz * sizeof(double)), *Hd = malloc(sz * sizeof(double));
#pragma omp for schedule(dynamic, 1)
    for (int i = nv - 1; i >= 0; i--) {
      double v = vv(i);
      static __thread int xu[NR + 1][NH], xd[NR + 1][NH];
      for (int m = 0; m <= NR; m++) for (int l = 0; l < NH; l++) {
        double r = v * m / NR;
        xu[m][l] = iv(v * (1 + ETA) + r * cos(M_PI * l / (2 * NH)));
        xd[m][l] = iv(v * (1 + ETA) - r * sin(M_PI * l / (2 * NH)));
      }
      for (int b = 0; b < nbx; b++) for (int m = 0; m <= NR; m++) {
        double *u = Hu + ((size_t)b * (NR + 1) + m) * (NH + 1), *d = Hd + ((size_t)b * (NR + 1) + m) * (NH + 1);
        u[0] = d[0] = 0;
        for (int l = 0; l < NH; l++) {
          u[l + 1] = u[l] + G[xu[m][l]][b] / (2 * NH);
          d[l + 1] = d[l] + G[xd[m][l]][b] / (2 * NH);
        }
      }
      for (int j = 0; j < nb; j++) N[i][j] = game(i, j, Hu, Hd);
    }
    free(Hu); free(Hd);
  }
  double mx = 0;
  for (int i = 0; i < nv; i++) {
    double cap = 1e300;
    for (int j = 0; j < nb; j++) {
      double x = N[i][j];
      if (j) { cap *= exp(aa(j) - aa(j - 1)); if (cap < x) x = cap; }
      if (x < 1) x = 1;
      if (i && N[i - 1][j] > x) x = N[i - 1][j];
      if (j && N[i][j - 1] > x) x = N[i][j - 1];
      N[i][j] = x;
      if (x < cap) cap = x;
      if (x / F[i][j] > mx) mx = x / F[i][j];
    }
  }
  return mx;
}

/* the two regions outside the grid, by cells, A_max side at A = A_max only */
static void outside(void) {
  double worst1 = 0, worst2 = 0;
  double vm = vv(nv - 1), am = aa(nb - 1);
  for (int c = 0; c <= 240; c++) {
    double Alo = c < 240 ? am * c / 240 : am, Ahi = c < 240 ? am * (c + 1) / 240 : am;
    double s1 = 0, s2 = 0, s3 = 0;
    for (int x = 0; x < 4000; x++) {
      double x0 = x * 0.02, x1 = x0 + 0.02, m = exp(-x0) - exp(-x1), B = (Ahi + x1) / 4, B4 = B * B * B * B;
      double t = 1 + ETA + sqrt((Ahi + x1) / M_PI) / vm, four = (2 + ETA) * (2 + ETA);
      if (t > 2 + ETA) t = 2 + ETA;
      double b = beta / 2, e1 = 1 / (2 - b) + B4 / (6 - b), e0 = 1 / (1 - b) + B4 / (5 - b);
      if (c == 240) {
        double z = (am + x1) / am, h0 = 1 + pow(am / 4, 4), z4 = z * z * z * z;
        double d1 = 1 / (2 - b) / h0 + z4 / (6 - b), d0 = 1 / (1 - b) / h0 + z4 / (5 - b);
        s1 += m * (four * d1 > d0 ? four * d1 : d0);
      }
      s3 += m * t * t * e1;
      s2 += m * (t * t * vm * vm * e1 + 9 * e0) / (vm * vm + 9);
    }
    double u = Alo / 4, h = 1 + u * u * u * u;
    if (c == 240) worst1 = s1;
    if (s3 > s2) s2 = s3;
    if (s2 / h > worst2) worst2 = s2 / h;
  }
  printf("outside: A > %.3f ratio %.4f;  v > %.3f ratio %.4f  (both must be < 1)\n", am, worst1, vm, worst2);
}

int main(int argc, char **argv) {
  beta = atof(argv[1]); K = atof(argv[2]);
  int iters = atoi(argv[3]);
  double q = exp(DL);
  rho = pow(q, -(2 - beta)); W0 = (1 - rho) * 2 / (2 - beta);
  nv = (int)(log(VTOP / V0) / DL) + 1; nb = (int)(log(ATOP / A0) / (2 * DL)) + 1;
  nvx = iv((2 + ETA) * vv(nv - 1)) + 2; nbx = ib(aa(nb - 1) + XT) + 2;
  if (nvx > MV || nbx > MB) { printf("tables too small\n"); return 1; }
  for (int x = 0; ; ) { ell[nl++] = x; if (x > JMAX) break; int y = (int)(x * 1.25); x = y > x ? y : x + 1; }
  nl--;
  printf("beta %.3f K %g ETA %g DL %g grid %d x %d (ext %d x %d) NX %d NR %d NH %d JMAX %d\n",
         beta, K, ETA, DL, nv, nb, nvx, nbx, NX, NR, NH, JMAX);
  outside();
  for (int i = 0; i < nv; i++) for (int j = 0; j < nb; j++) F[i][j] = 1;
  double inf = 1 + 2e-4, last = 0;
  for (int it = 1; it <= iters; it++) {
    double mx = pass(), fr = 0;
    for (int i = 0; i < nv; i++) for (int j = 0; j < nb; j++) {
      double z = N[i][j] / fs(i ? vv(i - 1) : 0, j ? aa(j - 1) : 0);
      if (z > fr) fr = z;
    }
    if (it % 3 == 0 || it <= 3 || mx <= 1 - 1e-6)
      printf("it %d  max new/old %.6f  max f/fs %.4f  f(%.2f,0)=%.4g f(1,0)=%.4g f(1,2)=%.4g\n", it, mx, fr,
             vv(nv - 1), N[nv - 1][0], N[iv(1.0)][0], N[iv(1.0)][ib(2.0)]);
    fflush(stdout);
    if (mx <= 1 - 1e-6 && it > 1) {
      printf("CLOSED: new <= (1 - 1e-6) old everywhere (new kept); max f/fs %.4f must be <= 1\n", fr);
      char name[4096]; const char *dir = getenv("OUT");
      snprintf(name, sizeof name, "%s/cert_table.txt", dir ? dir : ".");
      FILE *o = fopen(name, "w"); if (!o) return 0;
      fprintf(o, "%.17g %.17g %.17g %d %d\n", beta, K, (double)DL, nv, nb);
      for (int i = 0; i < nv; i++) { for (int j = 0; j < nb; j++) fprintf(o, "%.17g ", N[i][j]); fprintf(o, "\n"); }
      fclose(o);
      return 0;
    }
    double d = 0, lam, add = 0;
    for (int i = 0; i < nv; i++) for (int j = 0; j < nb; j++)
      if (vv(i) > 0.7 && vv(i) < 6 && aa(j) < 4) d += (N[i][j] - F[i][j]) / (1 + vv(i) * vv(i));
    lam = last > 0 && d > 0 ? d / last : 0;
    last = d;
    if (it % 6 == 0 && lam > 0.3 && lam < 0.997) { add = 1.3 * lam / (1 - lam); last = 0; }
    printf("   pass %d  sum of differences %.5g  ratio %.4f  extrapolate by %.3g\n", it, d, lam, add);
    fflush(stdout);
    for (int i = 0; i < nv; i++) for (int j = 0; j < nb; j++) {
      double x = N[i][j] * inf, up = N[i][j] - F[i][j];
      if (up > 0) x += add * up;
      if (i && F[i - 1][j] > x) x = F[i - 1][j];
      if (j && F[i][j - 1] > x) x = F[i][j - 1];
      if (x > F[i][j]) F[i][j] = x;
    }
  }
  printf("not certified after %d passes\n", iters);
  return 0;
}
