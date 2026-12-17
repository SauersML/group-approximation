/* chord.c N BOX STARTS : complete graph on N <= 5 points, strengths in (BOX, 1-BOX), doubles.
   W_h = E N^2 - E N(x)^2 Z(h x)^2 / Z(x)^2, N with sources A.  Chord property for an edge e, in tau = u_e^2, all other strengths fixed:
        W_h(tau) >= (1 - tau) W_h(0) + tau W_h(1).
   With it the flip inequality W_h >= 0 follows by induction over the edges (tau = 0: edge removed, tau = 1: edge contracted).
   Climbs for the largest  (chord - W) / E N^2  over all h and e.  Test 1: A = {0,1}.  Test 2: A = {0,1,2,3}.  Test 3: A = {0,1}, mean over all h
   instead of every h (enough for the comparison with the ferromagnet). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int n, m, ea[10], eb[10], fr[10], nf, bh, be;
static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double W(int A, const double *u, double *w) {
    static double Z[64], N[64]; double EN = 0;
    for (int c = 0; c < 1 << nf; c++) {
        int J = 0; for (int i = 0; i < nf; i++) if (c >> i & 1) J |= 1 << fr[i];
        double z = 0, x = 0;
        for (int s = 0; s < 1 << (n - 1); s++) {
            double q = 1;
            for (int e = 0; e < m; e++) q *= (J >> e ^ s >> ea[e] ^ s >> eb[e]) & 1 ? 1 - u[e] : 1 + u[e];
            z += q; x += __builtin_popcount(s & A) & 1 ? -q : q;
        }
        Z[c] = z; N[c] = x; EN += x * x;
    }
    for (int h = 0; h < 1 << nf; h++) {
        double s = 0; for (int c = 0; c < 1 << nf; c++) { double g = N[c] / Z[c] * Z[c ^ h]; s += g * g; }
        w[h] = EN - s;
    }
    return EN;
}
static double obj(int test, const double *t) {
    double u[10], w[64], w0[64], w1[64], best = -1e9;
    for (int e = 0; e < m; e++) u[e] = gs(t[e]);
    int A = test == 2 ? 15 : 3; double EN = W(A, u, w);
    for (int e = 0; e < m; e++) {
        double v = u[e], tau = v * v, sum = 0; u[e] = 0; W(A, u, w0); u[e] = 1; W(A, u, w1); u[e] = v;
        for (int h = 1; h < 1 << nf; h++) {
            double x = ((1 - tau) * w0[h] + tau * w1[h] - w[h]) / EN; sum += x;
            if (test != 3 && x > best) best = x, bh = h, be = e;
        }
        if (test == 3 && sum / (1 << nf) > best) best = sum / (1 << nf), bh = 0, be = e;
    }
    return best;
}
int main(int argc, char **argv) {
    n = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]);
    if (n > 5 || n < 3) return 1;
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { if (a) fr[nf++] = m; ea[m] = a; eb[m++] = b; }
    for (int test = 1; test <= 3; test++) {
        if (test == 2 && n < 4) continue;
        double best = -1e9, bt[10]; int over = 0, bb = 0, bbe = 0; srandom(5);
        for (int s = 0; s < starts; s++) {
            double t[10], q[10], h = 1.5; for (int e = 0; e < m; e++) t[e] = 8 * rnd() - 4;
            double v = obj(test, t); int vh = bh, ve = be;
            for (int k = 0; k < 300; k++) {
                for (int e = 0; e < m; e++) q[e] = t[e] + (rnd() < 0.5 ? h * (2 * rnd() - 1) : 0);
                double w = obj(test, q);
                if (w > v) { v = w; vh = bh; ve = be; for (int e = 0; e < m; e++) t[e] = q[e]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            over += v > 1e-12;
            if (v > best) { best = v; bb = vh; bbe = ve; for (int e = 0; e < m; e++) bt[e] = t[e]; }
        }
        printf("points %d box %g test %d: chord broken in %d of %d, largest %.6g, edge %d%d h", n, box, test, over, starts, best, ea[bbe], eb[bbe]);
        for (int i = 0; i < nf; i++) if (bb >> i & 1) printf(" %d%d", ea[fr[i]], eb[fr[i]]);
        printf(" at"); for (int e = 0; e < m; e++) printf(" %d%d:%.4f", ea[e], eb[e], gs(bt[e]));
        puts(""); fflush(stdout);
    }
}
