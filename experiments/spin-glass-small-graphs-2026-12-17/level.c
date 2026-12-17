/* level.c R BOX STARTS STEPS : level form.  Walk on V = (Z/2)^R as in walk.c, all steps (v, eps) with v != 0, h = 1 (steps along h are left out,
   they change neither the order of the ratios nor the signs below).  For every rho >= 1:
        F(rho) = sum over w with nu(w) > rho nu(w+h)  of  nu(w) nu(w+h) (g(w)^2 - g(w+h)^2)  >= 0 ?
   Climbs for the smallest  min_rho F(rho) / (sum of absolute values of its terms), leaving out sums of the size of rounding.
   Confirm a negative result with level_check.py. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, n, k, vs[32], es[32]; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(const double *t) {
    double a[16] = {1}, b[16] = {1}, x[16], z[16], rat[8], ter[8], best = 1, s = 0, q = 0; int m = 0;
    for (int i = 0; i < k; i++) {
        int v = vs[i]; double u = gs(t[i]), p = (1 + u) / 2, r = (1 - u) / 2, e = es[i] * r;
        for (int w = 0; w < n; w++) x[w] = p * a[w] + r * a[w ^ v], z[w] = p * b[w] + e * b[w ^ v];
        for (int w = 0; w < n; w++) a[w] = x[w], b[w] = z[w];
    }
    double N2 = 0; for (int w = 0; w < n; w++) N2 += a[w] * a[w];
    for (int w = 0; w < n; w += 2) {
        int c = a[w] >= a[w ^ 1] ? w : w ^ 1; double A = a[c], B = a[c ^ 1], g = b[c] / A, f = b[c ^ 1] / B, l = A / B, y = A * B * (g - f) * (g + f);
        int j = m++; while (j && rat[j - 1] < l) rat[j] = rat[j - 1], ter[j] = ter[j - 1], j--;
        rat[j] = l; ter[j] = y;
    }
    for (int j = 0; j < m; j++) {
        s += ter[j]; q += fabs(ter[j]);
        if (j + 1 < m && rat[j] < rat[j + 1] * (1 + 1e-9)) continue;
        if (rat[j] < 1 + 1e-9) break;                      /* equal ends: no orientation */
        if (q > 1e-9 * N2 && s / q < best) best = s / q;
    }
    return best;
}
int main(int argc, char **argv) {
    R = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]), steps = atoi(argv[4]);
    if (R < 2 || R > 4) return 1;
    n = 1 << R; for (int v = 2; v < n; v++) for (int e = 1; e > -2; e -= 2) vs[k] = v, es[k++] = e;
    double best = 9, bt[32]; int neg = 0; srandom(21);
    for (int s = 0; s < starts; s++) {
        double t[32], q[32], h = 1.5; for (int i = 0; i < k; i++) t[i] = rnd() < 0.5 ? 9 : 8 * rnd() - 4;
        double v = obj(t);
        for (int j = 0; j < steps; j++) {
            for (int i = 0; i < k; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
            double w = obj(q);
            if (w < v) { v = w; for (int i = 0; i < k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
            if (h < 1e-4) h = 1;
        }
        neg += v < -1e-6;
        if (v < best) { best = v; for (int i = 0; i < k; i++) bt[i] = t[i]; }
    }
    printf("R %d box %g: negative in %d of %d, smallest share %.4g", R, box, neg, starts, best);
    if (best < 0) for (int i = 0; i < k; i++) printf(" %d%c%.4f", vs[i], es[i] > 0 ? '+' : '-', gs(bt[i]));
    puts("");
}
