/* gridflip.c GRAPH          : the flip inequality on 5 points at every point of a grid of strengths (graphs and grids as in grid.c)
   gridflip.c 9 R K COUNT    : the same for COUNT random choices of K signed steps on (Z/2)^R with strengths from a list (few steps, no climbing)
   Inequality: sum_w g(w)^2 nu(w+h)^2 <= sum_w g(w)^2 nu(w)^2 for every h.  Printed: smallest (right - left)/right over all h.
   ctl as last argument: exponent 1 in place of 2 on nu, which is false and has to be found.
   fair as last argument: mean of g^2 for fair signs <= mean with weight nu;  abs: the same with |g|, false for general steps. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const int G[3][9][2] = {
    {{0,2},{0,3},{0,4},{1,2},{2,3},{3,4},{4,1}}, {{2,0},{2,3},{2,4},{2,1},{0,3},{3,4},{4,1}},
    {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}};
static const double V7[] = {0.01, 0.1, 0.3, 0.55, 0.8, 0.93, 0.99, 0.999}, V9[] = {0.03, 0.4, 0.8, 0.98};
static int ctl; static long bad; static double low = 9;
static int look(const double *z, const double *y, int n) {          /* 1 if this is the smallest value so far */
    double r = 0, c[32], a[32], worst = 9;
    if (ctl > 1) {
        double Z = 0, F = 0; for (int w = 0; w < n; w++) { double g = fabs(y[w] / z[w]); if (ctl == 2) g *= g; Z += z[w]; F += g; r += z[w] * g; }
        worst = F > 1e-200 ? r * n / (Z * F) - 1 : 9; if (worst < -1e-10) bad++;
        if (worst < low) { low = worst; return 1; }
        return 0;
    }
    for (int w = 0; w < n; w++) { double g = y[w] / z[w]; c[w] = g * g; a[w] = ctl ? z[w] : z[w] * z[w]; r += c[w] * a[w]; }
    if (r < 1e-200) return 0;
    for (int h = 1; h < n; h++) { double l = 0; for (int w = 0; w < n; w++) l += c[w] * a[w ^ h]; l = (r - l) / r; if (l < worst) worst = l; }
    if (worst < -1e-10) bad++;
    if (worst < low) { low = worst; return 1; }
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *la = argv[argc - 1]; ctl = !strcmp(la, "ctl") ? 1 : !strcmp(la, "fair") ? 2 : !strcmp(la, "abs") ? 3 : 0; int G0 = atoi(argv[1]);
    if (G0 == 9) {
        if (argc < 5) return 1;
        int R = atoi(argv[2]), K = atoi(argv[3]), n = 1 << R, bv[16] = {0}, be[16] = {0}; long N = atol(argv[4]); double bu[16] = {0};
        if (R > 5 || K > 16) return 1;
        srandom(41);
        for (long i = 0; i < N; i++) {
            double a[32] = {1}, b[32] = {1}, x[32], y[32], u[16]; int v[16], e[16];
            for (int k = 0; k < K; k++) {
                v[k] = 1 + random() % (n - 1); e[k] = random() & 1 ? 1 : -1; u[k] = V7[random() & 7];
                double p = (1 + u[k]) / 2, q = 1 - p;
                for (int w = 0; w < n; w++) x[w] = p * a[w] + q * a[w ^ v[k]], y[w] = p * b[w] + e[k] * q * b[w ^ v[k]];
                memcpy(a, x, sizeof a); memcpy(b, y, sizeof b);
            }
            int ok = 1; for (int w = 0; w < n; w++) if (a[w] <= 0) ok = 0;          /* the steps do not reach every point */
            if (ok && look(a, b, n)) for (int k = 0; k < K; k++) bv[k] = v[k], be[k] = e[k], bu[k] = u[k];
        }
        printf("R %d, %d steps%s: %ld choices, %ld below -1e-10, smallest %+.3e at", R, K, ctl == 1 ? " (control)" : ctl == 2 ? " (fair/planted, squares)" : ctl ? " (fair/planted, |g|)" : "", N, bad, low);
        for (int k = 0; k < K; k++) printf(" %d%c:%.3f", bv[k], be[k] > 0 ? '+' : '-', bu[k]);
        printf("\n"); return 0;
    }
    int m = G0 == 2 ? 9 : 7, f = m - 4, np = 1 << f, nv = m == 7 ? 8 : 4, sp[16][9], s0x[16];
    const double *V = m == 7 ? V7 : V9; long total = 1; for (int i = 0; i < m; i++) total *= nv;
    for (int s = 0; s < 16; s++) {
        int v[5] = {1, 0, 0, 0, 0}; for (int i = 1; i < 5; i++) v[i] = s >> (i - 1) & 1 ? -1 : 1;
        for (int e = 0; e < m; e++) sp[s][e] = v[G[G0][e][0]] * v[G[G0][e][1]];
        s0x[s] = v[1];
    }
    double lu[9] = {0};
    for (long id = 0; id < total; id++) {
        double u[9], tree[16], z[32], y[32]; long r = id; for (int e = 0; e < m; e++) u[e] = V[r % nv], r /= nv;
        for (int s = 0; s < 16; s++) { tree[s] = 1.0 / 16; for (int e = 0; e < 4; e++) tree[s] *= 1 + sp[s][e] * u[e]; }
        for (int k = 0; k < np; k++) {
            z[k] = y[k] = 0;
            for (int s = 0; s < 16; s++) { double t = tree[s]; for (int e = 0; e < f; e++) t *= 1 + (k >> e & 1 ? -1 : 1) * sp[s][e + 4] * u[e + 4]; z[k] += t; y[k] += s0x[s] * t; }
        }
        if (look(z, y, np)) for (int e = 0; e < m; e++) lu[e] = u[e];
    }
    printf("graph %d%s: %ld choices, %ld below -1e-10, smallest %+.3e at", G0, ctl == 1 ? " (control)" : ctl == 2 ? " (fair/planted, squares)" : ctl ? " (fair/planted, |g|)" : "", total, bad, low);
    for (int e = 0; e < m; e++) printf(" %d%d:%.3f", G[G0][e][0], G[G0][e][1], lu[e]);
    printf("\n");
}
