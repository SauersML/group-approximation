/* twist.c R MODE PHI BOX STARTS STEPS : is the summand of T a positive definite function on the quotient group?
   V = (Z/2)^R, h = 1.  f(w) = phi(t) nu(w) nu(w+h) (g(w)^2 - g(w+h)^2), t = (nu(w) - nu(w+h)) / (nu(w) + nu(w+h)); f(w+h) = f(w).
   MODE 0: steps with sign -1 only in direction s = 2; characters psi with psi(h) = psi(s) = 1.
   MODE 1: steps of both signs in every direction except h; characters psi with psi(h) = 1.
   PHI 0: t;  1: t/(1-t^2);  2: sign t;  3: t^3.
   Prints the smallest value of  sum_w psi(w) f(w) / sum_w |f(w)|  for psi = 1 and for psi not 1, and the place.
   Values where sum |f| is as small as rounding are left out. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static int R, mode, ph, n, k, vs[64], ep[64]; static double box;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static double gs(double t) { return box + (1 - 2 * box) / (1 + exp(-t)); }
static double phi(double t) { return ph == 0 ? t : ph == 1 ? t / (1 - t * t) : ph == 2 ? (t > 0) - (t < 0) : t * t * t; }
static double obj(int triv, const double *th, int *who) {
    double a[16] = {1}, b[16] = {1}, x[16], y[16], f[16], sum = 0, big = 0, best = 9;
    for (int i = 0; i < k; i++) {
        double u = gs(th[i]), p = (1 + u) / 2, q = (1 - u) / 2;
        for (int w = 0; w < n; w++) x[w] = p * a[w] + q * a[w ^ vs[i]], y[w] = p * b[w] + ep[i] * q * b[w ^ vs[i]];
        for (int w = 0; w < n; w++) a[w] = x[w], b[w] = y[w];
    }
    for (int w = 0; w < n; w++) {
        double A = a[w], B = a[w ^ 1], G = b[w] / A, H = b[w ^ 1] / B;
        f[w] = phi((A - B) / (A + B)) * A * B * (G * G - H * H);
        sum += fabs(f[w]); big += A * A;
    }
    if (sum < 1e-10 * big) return 9;
    for (int c = 0; c < n; c++) {
        if ((c & 1) || (mode == 0 && (c & 2)) || (triv ? c != 0 : c == 0)) continue;
        double z = 0; for (int w = 0; w < n; w++) z += __builtin_parity(c & w) ? -f[w] : f[w];
        z /= sum; if (z < best) { best = z; if (who) *who = c; }
    }
    return best;
}
int main(int argc, char **argv) {
    if (argc < 7) return 1;
    R = atoi(argv[1]); mode = atoi(argv[2]); ph = atoi(argv[3]); box = atof(argv[4]);
    int starts = atoi(argv[5]), steps = atoi(argv[6]);
    if (R < 2 || R > 4) return 1;
    n = 1 << R;
    for (int v = 2; v < n; v++) { vs[k] = v; ep[k++] = 1; if (mode || v == 2) { vs[k] = v; ep[k++] = -1; } }
    for (int triv = 1; triv >= 0; triv--) {
        double best = 9, bt[64] = {0}; int who = 0; srandom(17);
        for (int s = 0; s < starts; s++) {
            double t[64], q[64], h = 1.5; for (int i = 0; i < k; i++) t[i] = rnd() < 0.4 ? 9 : 8 * rnd() - 4;
            double v = obj(triv, t, 0);
            for (int j = 0; j < steps; j++) {
                for (int i = 0; i < k; i++) q[i] = t[i] + (rnd() < 0.3 ? h * (2 * rnd() - 1) : 0);
                double w = obj(triv, q, 0);
                if (w < v) { v = w; for (int i = 0; i < k; i++) t[i] = q[i]; h *= 1.3; } else h *= 0.97;
                if (h < 1e-4) h = 1;
            }
            if (v < best) { best = v; for (int i = 0; i < k; i++) bt[i] = t[i]; }
        }
        if (best > 8) { printf("R %d mode %d phi %d %s: no character or no value\n", R, mode, ph, triv ? "psi = 1" : "psi # 1"); continue; }
        obj(triv, bt, &who);
        printf("R %d mode %d phi %d %s: %.3e psi %d at", R, mode, ph, triv ? "psi = 1" : "psi # 1", best, who);
        for (int i = 0; i < k; i++) if (gs(bt[i]) < 0.9999 * (1 - box)) printf(" %d%c:%.4f", vs[i], ep[i] > 0 ? '+' : '-', gs(bt[i]));
        printf("\n");
    }
}
