/* planted.c N STARTS STEPS : largest value of  E_fair g^2 / E_planted g^2,  g = <s_0 s_1>, all bonds on N = 3, 4, 5 points, own strength for each.
   Weights: fair = 1, planted = Zhat (mean 1).  Climb over the strengths, rounding only; a value above 1 would refute "fair <= planted".
   Control: the same with the two sides exchanged must go above 1.   Also the largest E_planted g^2 / E_2 g^2 with weight Zhat^2 / E Zhat^2. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, S, A[10], B[10]; static signed char sg[16][10];
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double lo = 0.02, hi = 0.98;
static double gs(double t) { return lo + (hi - lo) / (1 + exp(-t)); }
static double obj(int what, const double *t) {
    double u[10], e0 = 0, e1 = 0, e2 = 0, z2 = 0; for (int i = 0; i < m; i++) u[i] = gs(t[i]);
    for (int J = 0; J < 1 << m; J++) {
        double Z = 0, N = 0;
        for (int s = 0; s < S; s++) { double q = 1; for (int i = 0; i < m; i++) q *= (J >> i & 1) == (sg[s][i] < 0) ? 1 + u[i] : 1 - u[i]; Z += q; N += q * sg[s][0]; }
        double g = N / Z; Z /= S; g *= g; e0 += g; e1 += g * Z; e2 += g * Z * Z; z2 += Z * Z;
    }
    double c = 1 << m; e0 /= c; e1 /= c; e2 /= z2;
    return what == 0 ? e0 / e1 : what == 1 ? e1 / e0 : e1 / e2;
}
int main(int argc, char **argv) {
    if (argc < 4) return 1;
    n = atoi(argv[1]); int starts = atoi(argv[2]), steps = atoi(argv[3]); if (n < 3 || n > 5) return 1;
    for (int b = 1; b < n; b++) for (int a = 0; a < b; a++) A[m] = a, B[m++] = b;      /* bond 0 joins 0 and 1 */
    S = 1 << (n - 1);
    for (int s = 0; s < S; s++) for (int i = 0; i < m; i++) { int a = A[i] ? s >> (A[i] - 1) & 1 : 0, b = s >> (B[i] - 1) & 1; sg[s][i] = a == b ? 1 : -1; }
    const char *nm[3] = {"fair / planted", "planted / fair (control)", "planted / Zhat^2"};
    for (int what = 0; what < 3; what++) {
        double best = 0, bt[10]; srandom(21);
        for (int k = 0; k < starts; k++) {
            double t[10], q[10], h = 1.5; for (int i = 0; i < m; i++) t[i] = rnd() < 0.3 ? -9 : rnd() < 0.3 ? 9 : 8 * rnd() - 4;
            double v = obj(what, t);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < m; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
                double w = obj(what, q); if (w > v) { v = w; for (int i = 0; i < m; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-3) h = 1;
            }
            if (v > best) { best = v; for (int i = 0; i < m; i++) bt[i] = t[i]; }
        }
        printf("%d points, %s: largest %.9f at", n, nm[what], best); for (int i = 0; i < m; i++) printf(" %d%d:%.3f", A[i], B[i], gs(bt[i])); printf("\n");
    }
}
