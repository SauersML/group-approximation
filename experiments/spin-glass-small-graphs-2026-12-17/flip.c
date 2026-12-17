/* flip.c N BOX STARTS : complete graph on N <= 5 points, strengths u_e in (BOX, 1-BOX), doubles.
   Flip inequality: E N_A(x)^2 Z(h x)^2 / Z(x)^2 <= E N_A(x)^2 for EVERY sign pattern h.  A = {0,1} (test 1), A = {0,1,2,3} (test 2).
   Test 3: single edge 23 and A = {0,1}, unweighted: -E m g (h - m g) / E m^2 with m = <s2 s3>, g = <s0 s1>, h = <s0 s1 s2 s3>  (above 0: negative)
   Climbs for the largest ratio over all h that are not trivial. Anything above 1 needs fractions. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, ea[10], eb[10], fr[10], nf, bh;
static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(int test, const double *t) {
    static double Z[64], N[64]; double u[10], a = 0, b = 0, EN = 0;
    for (int e = 0; e < m; e++) u[e] = gs(t[e]);
    int A = test == 2 ? 15 : 3;
    for (int c = 0; c < 1 << nf; c++) {
        int J = 0; for (int i = 0; i < nf; i++) if (c >> i & 1) J |= 1 << fr[i];
        double z = 0, x = 0, M = 0, H = 0;
        for (int s = 0; s < 1 << (n - 1); s++) {
            double w = 1;
            for (int e = 0; e < m; e++) w *= (J >> e ^ s >> ea[e] ^ s >> eb[e]) & 1 ? 1 - u[e] : 1 + u[e];
            z += w; x += __builtin_popcount(s & A) & 1 ? -w : w;
            M += __builtin_popcount(s & 12) & 1 ? -w : w; H += __builtin_popcount(s & 15) & 1 ? -w : w;
        }
        Z[c] = z; N[c] = x; EN += x * x; M /= z; H /= z; x /= z; a += M * x * (H - M * x); b += M * M;
    }
    if (test == 3) return -a / b;
    double best = 0;
    for (int h = 1; h < 1 << nf; h++) {
        double s = 0; for (int c = 0; c < 1 << nf; c++) { double g = N[c] / Z[c] * Z[c ^ h]; s += g * g; }
        if (s / EN > best) best = s / EN, bh = h;
    }
    return best;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]);
    if (n > 5 || n < 4) return 1;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { if (a) fr[nf++] = m; ea[m] = a; eb[m++] = b; }
    for (int test = 1; test <= 3; test++) {
        double best = -1e9, bt[10]; int over = 0, bb = 0; srandom(11);
        for (int s = 0; s < starts; s++) {
            double t[10], q[10], h = 1.5; for (int e = 0; e < m; e++) t[e] = 8 * rnd() - 4;
            double v = obj(test, t); int vh = bh;
            for (int k = 0; k < 400; k++) {
                for (int e = 0; e < m; e++) q[e] = t[e] + (rnd() < 0.5 ? h * (2 * rnd() - 1) : 0);
                double w = obj(test, q);
                if (w > v) { v = w; vh = bh; for (int e = 0; e < m; e++) t[e] = q[e]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            over += v > (test == 3 ? 1e-14 : 1 + 1e-12);
            if (v > best) { best = v; bb = vh; for (int e = 0; e < m; e++) bt[e] = t[e]; }
        }
        printf("points %d box %g test %d: over the line %d of %d, largest %.15g, h %d at", n, box, test, over, starts, best, bb);
        for (int e = 0; e < m; e++) printf(" %d%d:%.4f", ea[e], eb[e], gs(bt[e]));
        puts(""); fflush(stdout);
    }
}
