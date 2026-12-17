/* walk.c R BOX STARTS STEPS : the flip inequality without a graph.
   Group V = (Z/2)^R.  For every v != 0 and every sign eps a step (v, eps) with strength u in (BOX, 1-BOX):
     nu = product (convolution) of  (1+u)/2 d_0 + (1-u)/2 d_v,    M = the same with eps (1-u)/2.
   Question: sum_w M(w)^2 nu(w+h)^2 / nu(w)^2 <= sum_w M(w)^2 for every h.  Graphs with R independent cycles are the special cases where the
   steps come from a graph; here all 2 (2^R - 1) steps are allowed.  Climbs for the largest ratio. Doubles; nu is a sum of positive terms. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, n, k, bh; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(const double *t) {
    double a[16] = {1}, b[16] = {1}, x[16], y[16], s = 0, best = 0;
    for (int i = 0; i < k; i++) {
        int v = i / 2 + 1; double u = gs(t[i]), p = (1 + u) / 2, q = (1 - u) / 2, e = i & 1 ? -q : q;
        for (int w = 0; w < n; w++) x[w] = p * a[w] + q * a[w ^ v], y[w] = p * b[w] + e * b[w ^ v];
        for (int w = 0; w < n; w++) a[w] = x[w], b[w] = y[w];
    }
    for (int w = 0; w < n; w++) s += b[w] * b[w];
    for (int h = 1; h < n; h++) {
        double c = 0; for (int w = 0; w < n; w++) { double g = b[w] / a[w] * a[w ^ h]; c += g * g; }
        if (c / s > best) best = c / s, bh = h;
    }
    return best;
}
int main(int argc, char **argv) {
    R = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]), steps = atoi(argv[4]);
    if (R < 1 || R > 4) return 1;
    n = 1 << R; k = 2 * (n - 1); srandom(3);
    double best = 0, bt[30]; int over = 0, bb = 0;
    for (int s = 0; s < starts; s++) {
        double t[30], q[30], h = 1.5; for (int i = 0; i < k; i++) t[i] = rnd() < 0.3 ? 6 : 8 * rnd() - 4;
        double v = obj(t); int vh = bh;
        for (int j = 0; j < steps; j++) {
            for (int i = 0; i < k; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
            double w = obj(q);
            if (w > v) { v = w; vh = bh; for (int i = 0; i < k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
            if (h < 1e-4) h = 1;
        }
        over += v > 1 + 1e-10;
        if (v > best) { best = v; bb = vh; for (int i = 0; i < k; i++) bt[i] = t[i]; }
    }
    printf("R %d box %g: above 1 in %d of %d, largest %.12g, h %d at", R, box, over, starts, best, bb);
    for (int i = 0; i < k; i++) printf(" %d%c%.3f", i / 2 + 1, i & 1 ? '-' : '+', gs(bt[i]));
    puts("");
}
