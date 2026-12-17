/* cov.c R BOX STARTS STEPS : walk on U = (Z/2)^R (here R = r - 1), every step has v != 0 and two signs (eps, eta).
   P = law of the end w, t = E[eta|w], al = E[eps|w], be = E[eps eta|w].
     E_i = sum_w P^2 t^(2i+1) (al - be t)(be - al t),   al - be t = Cov(eps eta, eta | w),  be - al t = Cov(eps, eta | w).
   Climbs for the smallest  E_i / sum of absolute values, i = 0, 1, 2, 5.  Points where everything is of the size of rounding are left out
   (value 1).  A negative result still has to be confirmed with fractions (cov_check.py). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, n, k; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(const double *t, int I) {
    double f[4][8] = {{0}}, x[8], s = 0, q = 0, big = 0; for (int c = 0; c < 4; c++) f[c][0] = 1;
    for (int i = 0; i < k; i++) {
        int v = i / 4 + 1, e = i & 1, h = i >> 1 & 1; double u = gs(t[i]), p = (1 + u) / 2, r = (1 - u) / 2;
        for (int c = 0; c < 4; c++) {                 /* c = 0: 1, 1: eps, 2: eta, 3: eps eta */
            double z = ((c & 1 & e) ^ (c >> 1 & h)) ? -r : r;
            for (int w = 0; w < n; w++) x[w] = p * f[c][w] + z * f[c][w ^ v];
            for (int w = 0; w < n; w++) f[c][w] = x[w];
        }
    }
    for (int w = 0; w < n; w++) {
        double P = f[0][w], a = f[1][w] / P, y = f[2][w] / P, b = f[3][w] / P, c = P * P * pow(y, 2 * I + 1) * (a - b * y) * (b - a * y);
#ifdef VAR
        c /= 1 - y * y;                               /* T_j of group-form.md */
#endif
        s += c; q += fabs(c); double m = P * P * pow(fabs(y), 2 * I + 1); if (m > big) big = m;
    }
    return q > 1e-9 * big && q > 0 ? s / q : 1;
}
int main(int argc, char **argv) {
    R = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]), steps = atoi(argv[4]), is[] = {0, 1, 2, 5};
    if (R < 1 || R > 3) return 1;
    n = 1 << R; k = 4 * (n - 1);
    for (int c = 0; c < 4; c++) {
        double best = 9, bt[32]; int neg = 0; srandom(9);
        for (int s = 0; s < starts; s++) {
            double t[32], q[32], h = 1.5; for (int i = 0; i < k; i++) t[i] = rnd() < 0.4 ? 8 : 8 * rnd() - 4;
            double v = obj(t, is[c]);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < k; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
                double w = obj(q, is[c]);
                if (w < v) { v = w; for (int i = 0; i < k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            neg += v < -1e-6;
            if (v < best) { best = v; for (int i = 0; i < k; i++) bt[i] = t[i]; }
        }
        printf("R %d box %g i = %d: negative in %d of %d, smallest share %.4g", R, box, is[c], neg, starts, best);
        if (best < 0) { printf(" at"); for (int i = 0; i < k; i++) printf(" %d%c%c%.4f", i / 4 + 1, i & 1 ? '-' : '+', i >> 1 & 1 ? '-' : '+', gs(bt[i])); }
        puts("");
    }
}
