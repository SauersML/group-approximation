/* threshold.c N STARTS STEPS : for which n is  E Zhat^n g^2 / E Zhat^n  >=  E g^2  for all strengths ?   g = <s_0 s_1>, fair signs, N = 3, 4 points.
   Climbs over the strengths for the smallest value of log(left / right), divided by the variance of g^2 scale to avoid the trivial corner.
   n = 1: planted signs, n = 2: the ferromagnet.  A negative value is a counterexample for this n (rounding only, so the size is printed). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, S, A[6], B[6]; static signed char sg[8][6]; static const double lo = 0.001, hi = 0.999;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return lo + (hi - lo) / (1 + exp(-t)); }
static double obj(double ex, const double *t, double *rel) {
    double u[6], e0 = 0, en = 0, zn = 0, var = 0; for (int i = 0; i < m; i++) u[i] = gs(t[i]);
    static double g2[64], z[64]; int c = 1 << m;
    for (int J = 0; J < c; J++) {
        double Z = 0, N = 0;
        for (int s = 0; s < S; s++) { double q = 1; for (int i = 0; i < m; i++) q *= (J >> i & 1) == (sg[s][i] < 0) ? 1 + u[i] : 1 - u[i]; Z += q; N += q * sg[s][0]; }
        g2[J] = N / Z * (N / Z); z[J] = pow(Z / S, ex); e0 += g2[J]; zn += z[J];
    }
    e0 /= c; zn /= c;
    double cov = 0, vz = 0; for (int J = 0; J < c; J++) { cov += (g2[J] - e0) * (z[J] - zn); var += (g2[J] - e0) * (g2[J] - e0); vz += (z[J] - zn) * (z[J] - zn); }
    (void)en; if (rel) *rel = cov / c / (zn * e0);
    if (var < 1e-14 * c || vz < 1e-14 * c) return 1;
    return cov / sqrt(var * vz);                 /* correlation of Zhat^n and g^2 under fair signs */
}
int main(int argc, char **argv) {
    if (argc < 4) return 1;
    n = atoi(argv[1]); int starts = atoi(argv[2]), steps = atoi(argv[3]); if (n < 3 || n > 4) return 1;
    for (int b = 1; b < n; b++) for (int a = 0; a < b; a++) A[m] = a, B[m++] = b;
    S = 1 << (n - 1);
    for (int s = 0; s < S; s++) for (int i = 0; i < m; i++) { int a = A[i] ? s >> (A[i] - 1) & 1 : 0, b = s >> (B[i] - 1) & 1; sg[s][i] = a == b ? 1 : -1; }
    double ex[] = {0.05, 0.25, 0.5, 0.7, 0.8, 0.9, 0.95, 1, 1.05, 1.5, 2};
    for (int e = 0; e < 11; e++) {
        double best = 9, bt[6] = {0}, rel; srandom(5);
        for (int k = 0; k < starts; k++) {
            double t[6], q[6], h = 1.5; for (int i = 0; i < m; i++) t[i] = 14 * rnd() - 7;
            double v = obj(ex[e], t, 0);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < m; i++) { q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0); if (q[i] > 12) q[i] = 12; if (q[i] < -12) q[i] = -12; }
                double w = obj(ex[e], q, 0); if (w < v) { v = w; for (int i = 0; i < m; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-3) h = 1;
            }
            if (v < best) { best = v; for (int i = 0; i < m; i++) bt[i] = t[i]; }
        }
        obj(ex[e], bt, &rel);
        printf("%d points n %.2f: smallest correlation %+.6f, relative difference %+.2e at", n, ex[e], best, rel); for (int i = 0; i < m; i++) printf(" %d%d:%.4f", A[i], B[i], gs(bt[i])); printf("\n");
    }
}
