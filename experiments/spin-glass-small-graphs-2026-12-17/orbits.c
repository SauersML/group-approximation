/* orbits.c R BOX STARTS STEPS : all steps with sign -1 go in one direction s = 2, strength u; steps with sign + in every direction except h = 1.
   kappa = law of the + steps, nu = p kappa + q kappa_s, p = (1+u)/2, q = (1-u)/2.  An orbit {w, w+s, w+h, w+s+h} contributes, for phi(t) = t,
     F = t1 (x'y' a/b - xy b/a) + t2 (x'y' c/d - xy d/c),   x = kappa(w), y = kappa(w+s), x' = kappa(w+h), y' = kappa(w+s+h),
     a = nu(w), b = nu(w+h), c = nu(w+s), d = nu(w+s+h), t1 = (a-b)/(a+b), t2 = (c-d)/(c+d).       (T_0 = 4 p q sum of F)
   Test 1: largest ( - sum of the negative F ) / F(orbit of 0).       Below 1: T_0 >= 0.
   Test 2: smallest F(orbit of 0) / sum |F|, to see that the orbit of 0 is never small.
   Test 3: as test 1 with phi = sign. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, n, k, vs[32]; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double obj(int test, const double *t) {
    double f[16] = {1}, x[16], v[16], neg = 0, sum = 0, F0 = 0;
    for (int i = 0; i < k; i++) {
        double u = gs(t[i]), p = (1 + u) / 2, q = (1 - u) / 2;
        for (int w = 0; w < n; w++) x[w] = p * f[w] + q * f[w ^ vs[i]];
        for (int w = 0; w < n; w++) f[w] = x[w];
    }
    double u = gs(t[k]), p = (1 + u) / 2, q = (1 - u) / 2, big = 0;
    for (int w = 0; w < n; w++) v[w] = p * f[w] + q * f[w ^ 2], big += v[w] * v[w];
    for (int w = 0; w < n; w += 4) {
        double g = f[w] * f[w ^ 2], h = f[w ^ 1] * f[w ^ 3], F = 0;
        for (int j = 0; j < 4; j += 2) {
            double a = v[w ^ j], b = v[w ^ j ^ 1], s = (a - b) / (a + b), c = test == 3 ? (s > 0) - (s < 0) : s;
            F += c * (h * a / b - g * b / a);
        }
        if (w == 0) F0 = F;
        if (F < 0) neg -= F;
        sum += fabs(F);
    }
    if (F0 < 1e-11 * big) return test == 2 ? -1 : -9;      /* size of rounding */
    return test == 2 ? -F0 / sum : neg / F0;
}
int main(int argc, char **argv) {
    R = atoi(argv[1]); box = atof(argv[2]); int starts = atoi(argv[3]), steps = atoi(argv[4]);
    if (R < 2 || R > 4) return 1;
    n = 1 << R; for (int v = 2; v < n; v++) vs[k++] = v;
    for (int test = 1; test <= 3; test++) {
        double best = -99, bt[32]; srandom(31);
        for (int s = 0; s < starts; s++) {
            double t[32], q[32], h = 1.5; for (int i = 0; i <= k; i++) t[i] = rnd() < 0.4 ? 9 : 8 * rnd() - 4;
            double v = obj(test, t);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i <= k; i++) q[i] = t[i] + (rnd() < 0.4 ? h * (2 * rnd() - 1) : 0);
                double w = obj(test, q);
                if (w > v) { v = w; for (int i = 0; i <= k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            if (v > best) { best = v; for (int i = 0; i <= k; i++) bt[i] = t[i]; }
        }
        printf("R %d box %g test %d: %.6f at", R, box, test, test == 2 ? -best : best);
        for (int i = 0; i < k; i++) printf(" %d:%.4f", vs[i], gs(bt[i]));
        printf(" u:%.4f\n", gs(bt[k]));
    }
}
