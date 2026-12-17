/* triple.c N BOX STARTS : complete graph on 3 <= N <= 5 points, signs +-, strength u_e in (BOX, 1-BOX) for each edge.
   m = <s0 s1>, b = <s0 s2>, c = <s1 s2>.  T = E m b c.  Climbs for the largest value of
     test 1: -T / E m^2             (above 0 would make T negative)
     test 2: E m^2 c^2 / T          (above 1 would refute T >= E m^2 c^2; equality on the path 0 - 1 - 2)
     test 3: E (b^2+c^2)(3m^2-m^4)/(1-m^2)^2 / (4 E mbc/(1-m^2)^2)   (above 1 refutes the one-step inequality for a new point tied to 0 and 1
             by two bonds of strength 1) */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, ea[10], eb[10];
static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(int test, const double *t) {
    double u[10], T = 0, S = 0, Q = 0, L = 0, R = 0;
    for (int e = 0; e < m; e++) u[e] = gs(t[e]);
    for (int J = 0; J < 1 << m; J++) {
        double Z = 0, M = 0, B = 0, C = 0;
        for (int s = 0; s < 1 << (n - 1); s++) {
            double w = 1;
            for (int e = 0; e < m; e++) w *= (J >> e ^ s >> ea[e] ^ s >> eb[e]) & 1 ? 1 - u[e] : 1 + u[e];
            int x = s & 1, y = s >> 1 & 1, z = s >> 2 & 1;
            Z += w; M += x ^ y ? -w : w; B += x ^ z ? -w : w; C += y ^ z ? -w : w;
        }
        M /= Z; B /= Z; C /= Z;
        double k = (1 - M * M) * (1 - M * M);
        T += M * B * C; S += M * M; Q += M * M * C * C;
        L += (B * B + C * C) * (3 * M * M - M * M * M * M) / k; R += 4 * M * B * C / k;
    }
    if (test == 1) return -T / S;
    if (test == 2) return T > 0 ? Q / T : 1e9;
    return R > 0 ? L / R : 1e9;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]);
    if (n > 5 || n < 3) return 1;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { ea[m] = a; eb[m++] = b; }
    for (int test = 1; test <= 3; test++) {
        double best = -1e9, bt[10]; srandom(7);
        for (int s = 0; s < starts; s++) {
            double t[10], q[10], h = 1.5; for (int e = 0; e < m; e++) t[e] = 8 * rnd() - 4;
            double v = obj(test, t);
            for (int k = 0; k < 400; k++) {
                for (int e = 0; e < m; e++) q[e] = t[e] + (rnd() < 0.5 ? h * (2 * rnd() - 1) : 0);
                double w = obj(test, q);
                if (w > v) { v = w; for (int e = 0; e < m; e++) t[e] = q[e]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            if (v > best) { best = v; for (int e = 0; e < m; e++) bt[e] = t[e]; }
        }
        printf("points %d box %g test %d: largest %.12g at", n, box, test, best);
        for (int e = 0; e < m; e++) printf(" %d%d:%.4f", ea[e], eb[e], gs(bt[e]));
        puts(""); fflush(stdout);
    }
}
