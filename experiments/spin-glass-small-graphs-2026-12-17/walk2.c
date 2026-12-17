/* walk2.c R BOX STARTS STEPS : the reduced inequality on V = (Z/2)^R, h = 1 (all h != 0 are alike).
   nu, M as in walk.c, all steps (v, eps) with v != 0, h.  For a pair w, w+h: P = nu + nu_h, Q = nu - nu_h, K = P^2 - Q^2, D = P^2 - y Q^2,
   L = 2 (M nu_h + M_h nu), R = 2 (M nu_h - M_h nu).
     test Y : T(y) = sum over pairs  P Q L R / (K D)                              for y = 0, 1/2, 0.9, 1
     test S : S(1,y) = T(y) + (1-y) sum (P Q L)^2 / (K D^2)  for y = 0, 1/2, 0.9  (>= 0 for all y is what is needed)
   Climbs for the smallest  sum / sum of absolute values of the terms.  Doubles. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, n, k, vs[32], es[32]; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(const double *t, double y, int sq) {
    double a[16] = {1}, b[16] = {1}, x[16], z[16], s = 0, q = 0;
    for (int i = 0; i < k; i++) {
        int v = vs[i]; double u = gs(t[i]), p = (1 + u) / 2, r = (1 - u) / 2, e = es[i] * r;
        for (int w = 0; w < n; w++) x[w] = p * a[w] + r * a[w ^ v], z[w] = p * b[w] + e * b[w ^ v];
        for (int w = 0; w < n; w++) a[w] = x[w], b[w] = z[w];
    }
    for (int w = 0; w < n; w += 2) {
        double A = a[w], B = a[w ^ 1], g = b[w] / A, f = b[w ^ 1] / B, P = A + B, Q = A - B, K = 4 * A * B, D = P * P - y * Q * Q;
        double L = 2 * A * B * (g + f), S = 2 * A * B * (g - f), c = P * Q * L * S / (K * D), d = sq ? (1 - y) * P * Q * L * P * Q * L / (K * D * D) : 0;
        s += c + d; q += fabs(c) + d;
    }
    return q > 0 ? s / q : 1;
}
int main(int argc, char **argv) {
    R = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]), steps = atoi(argv[4]);
    if (R < 2 || R > 4) return 1;
    n = 1 << R; for (int v = 2; v < n; v++) for (int e = 1; e > -2; e -= 2) vs[k] = v, es[k++] = e;
    double ys[] = {0, 0.5, 0.9, 1};
    for (int sq = 0; sq < 2; sq++) for (int c = 0; c < 4 - sq; c++) {
        double best = 9, bt[32]; int neg = 0; srandom(4);
        for (int s = 0; s < starts; s++) {
            double t[32], q[32], h = 1.5; for (int i = 0; i < k; i++) t[i] = rnd() < 0.4 ? 8 : 8 * rnd() - 4;
            double v = obj(t, ys[c], sq);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < k; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
                double w = obj(q, ys[c], sq);
                if (w < v) { v = w; for (int i = 0; i < k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            neg += v < -1e-9;
            if (v < best) { best = v; for (int i = 0; i < k; i++) bt[i] = t[i]; }
        }
        printf("R %d box %g %s y = %.1f: negative in %d of %d, smallest share %.4g at", R, box, sq ? "S(1,y)" : "T(y)  ", ys[c], neg, starts, best);
        if (best < 0) for (int i = 0; i < k; i++) if (gs(bt[i]) < 0.97) printf(" %d%c%.3f", vs[i], es[i] > 0 ? '+' : '-', gs(bt[i]));
        puts("");
    }
}
