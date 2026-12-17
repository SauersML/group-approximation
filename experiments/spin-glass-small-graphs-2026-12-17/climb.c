/* climb.c N BOX STARTS : complete graph on N <= 5 points, signs +-, a strength u_e in (BOX, 1-BOX) for each edge, looking for a violation.
   Test 1: glass / ferromagnet, E<s0 s1>^2 against E N^2 / E Z^2.
   Test 2: one step, E<s0 s1>^2 against sum over v of u_{0v}^2 E<s_v s1>^2 with the point 0 taken away (v = 1 gives 1).
   Doubles; all weights are positive, so a ratio is good to about 1e-14.  Anything above 1 has to be confirmed with fractions. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, ea[10], eb[10];
static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
/* mean square correlation between p and 1 on the points from "from" on; also E N^2, E Z^2 */
static double ms(const double *u, int from, int p, double *NN, double *ZZ) {
    double g = 0; *NN = *ZZ = 0; int c = 0, id[10];
    for (int e = 0; e < m; e++) if (ea[e] >= from) id[c++] = e;
    for (int J = 0; J < 1 << c; J++) {
        double Z = 0, N = 0;
        for (int s = 0; s < 1 << n; s += 1 << from) {
            if (s >> (n - 1) & 1) break;
            double w = 1;
            for (int i = 0; i < c; i++) {
                int e = id[i], k = (J >> i ^ s >> ea[e] ^ s >> eb[e]) & 1;
                w *= k ? 1 - u[e] : 1 + u[e];
            }
            Z += w; N += ((s >> p ^ s >> 1) & 1) ? -w : w;
        }
        g += N / Z * (N / Z); *NN += N * N; *ZZ += Z * Z;
    }
    return g / (1 << c);
}
static double ratio(int test, const double *t) {
    double u[10], a, b, x, y; for (int e = 0; e < m; e++) u[e] = gs(t[e]);
    double g = ms(u, 0, 0, &a, &b);
    if (test == 1) return g / (a / b);
    double r = 0;
    for (int e = 0; e < m; e++) if (ea[e] == 0) r += u[e] * u[e] * (eb[e] == 1 ? 1 : ms(u, 1, eb[e], &x, &y));
    return g / r;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]);
    if (n > 5) return 1;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { ea[m] = a; eb[m++] = b; }
    for (int test = 1; test <= 2; test++) {
        double best = 0, bt[10]; int over = 0; srandom(7);
        for (int s = 0; s < starts; s++) {
            double t[10], q[10], h = 1.5; for (int e = 0; e < m; e++) t[e] = 8 * rnd() - 4;
            double v = ratio(test, t);
            for (int k = 0; k < 400; k++) {
                for (int e = 0; e < m; e++) q[e] = t[e] + (rnd() < 0.5 ? h * (2 * rnd() - 1) : 0);
                double w = ratio(test, q);
                if (w > v) { v = w; for (int e = 0; e < m; e++) t[e] = q[e]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            over += v > 1 + 1e-12;
            if (v > best) { best = v; for (int e = 0; e < m; e++) bt[e] = t[e]; }
        }
        printf("points %d box %g test %d: starts above 1: %d of %d, largest ratio 1 %+.3e at", n, box, test, over, starts, best - 1);
        for (int e = 0; e < m; e++) printf(" %d%d:%.4f", ea[e], eb[e], gs(bt[e]));
        puts(""); fflush(stdout);
    }
}
