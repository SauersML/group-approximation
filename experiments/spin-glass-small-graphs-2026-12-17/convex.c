/* convex.c N STARTS STEPS : is  E Zhat phi(|g|) >= E phi(|g|)  for every increasing convex phi, g = <s_0 s_1>, fair signs, N = 4 or 5 points ?
   It is enough to look at phi = (|g| - c)_+ with c = 0 or one of the values of |g|.  Climb for the smallest value of E (Zhat - 1) phi / E phi (c at least 1e-7 below the largest |g|).
   Control: the reversed sign.  Second part: k double bonds of strength p in series with a weak bond, beside one bond a:
   sign of E Zhat^n g^2 / E Zhat^n - E g^2 near the predicted threshold n = 1 - 2^-k. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, S, A[10], B[10]; static signed char sg[16][10];
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return 0.002 + 0.996 / (1 + exp(-t)); }
typedef struct { double g, z; } P;
static int cmp(const void *a, const void *b) { double d = ((const P *)b)->g - ((const P *)a)->g; return (d > 0) - (d < 0); }
static double obj(const double *t, int sign, double *at) {
    static P p[1024]; double u[10], zz = 0, eg = 0; int c = 1 << m; for (int i = 0; i < m; i++) u[i] = gs(t[i]);
    for (int J = 0; J < c; J++) {
        double Z = 0, N = 0;
        for (int s = 0; s < S; s++) { double q = 1; for (int i = 0; i < m; i++) q *= (J >> i & 1) == (sg[s][i] < 0) ? 1 + u[i] : 1 - u[i]; Z += q; N += q * sg[s][0]; }
        p[J].g = fabs(N / Z); p[J].z = Z / S - 1; zz += p[J].z * p[J].z; eg += p[J].g;
    }
    zz /= c; eg /= c; if (zz < 1e-12) return 1;
    qsort(p, c, sizeof(P), cmp); double w = 0, v = 0, y = 0, low = 1e9;           /* c goes down from the largest |g|; v = sum z (|g| - c)_+ */
    for (int i = 0; i < c; i++) { double next = i + 1 < c ? p[i + 1].g : 0; w += sign * p[i].z; v += w * (p[i].g - next); y += (i + 1) * (p[i].g - next);
        if (p[0].g - next > 1e-7 && v / y < low) { low = v / y; if (at) *at = next; } }
    return low;
}
int main(int argc, char **argv) {
    if (argc < 4) return 1;
    n = atoi(argv[1]); int starts = atoi(argv[2]), steps = atoi(argv[3]); if (n < 3 || n > 5) return 1;
    for (int b = 1; b < n; b++) for (int a = 0; a < b; a++) A[m] = a, B[m++] = b;
    S = 1 << (n - 1);
    for (int s = 0; s < S; s++) for (int i = 0; i < m; i++) { int a = A[i] ? s >> (A[i] - 1) & 1 : 0, b = s >> (B[i] - 1) & 1; sg[s][i] = a == b ? 1 : -1; }
    for (int sign = 1; sign >= -1; sign -= 2) {
        double best = 9, bt[10] = {0}, at = 0; srandom(8);
        for (int k = 0; k < starts; k++) {
            double t[10], q[10], h = 1.5; for (int i = 0; i < m; i++) t[i] = 12 * rnd() - 6;
            double v = obj(t, sign, 0);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < m; i++) { q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0); if (fabs(q[i]) > 9) q[i] = q[i] > 0 ? 9 : -9; }
                double w = obj(q, sign, 0); if (w < v) { v = w; for (int i = 0; i < m; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-3) h = 1;
            }
            if (v < best) { best = v; for (int i = 0; i < m; i++) bt[i] = t[i]; }
        }
        obj(bt, sign, &at);
        printf("%d points%s: smallest %.3e, c = %.5f at", n, sign < 0 ? " (control)" : "", best, at); for (int i = 0; i < m; i++) printf(" %d%d:%.4f", A[i], B[i], gs(bt[i])); printf("\n");
    }
    if (n > 3) return 0;
    long double a = 1 - 1e-4L, w = 1e-4L, p = 1 - 1e-40L * 0 - 1e-9L;
    for (int k = 1; k <= 5; k++) for (int d = -1; d <= 1; d += 2) {
        long double ex = 1 - powl(2, -k) + d * 0.02L, e0 = 0, en = 0, zn = 0, open = 2 * p / (1 + p * p);
        for (int j = 0; j <= k; j++) {              /* j of the k double bonds agree; each: weight 1/2, Zhat factor 1 +- p^2, correlation open or 0 */
            long double bin = 1; for (int i = 0; i < j; i++) bin = bin * (k - i) / (i + 1);
            long double pr = bin * powl(0.5L, k), z = powl(1 + p * p, j) * powl(1 - p * p, k - j), r = j == k ? w * powl(open, k) : 0;
            for (int s = -1; s <= 1; s += 2) { long double g = (a + s * r) / (1 + s * a * r), q = powl(z * (1 + s * a * r), ex); e0 += pr / 2 * (g * g - a * a); en += pr / 2 * q * (g * g - a * a); zn += pr / 2 * q; }
        }
        printf("k %d, n = 1 - 2^-k %+.2f: weighted - fair = %+.3Le\n", k, d * 0.02, en / zn - e0);
    }
}
