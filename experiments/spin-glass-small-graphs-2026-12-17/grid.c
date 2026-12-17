/* grid.c GRAPH [n [Q]] : fair below planted on 5 points, every point of a grid of strengths (no climbing, so nothing can get stuck).
   GRAPH 0: wheel without a spoke (0 = hub, x = rim), 1: wheel without a rim bond, 2: all bonds on 5 points but 0x.
   For each choice: smallest value over c of  sum (w - mean w)(|g| - c)_+ / sum (|g| - c)_+ ,  w = Zhat^n / mean (n = 1 unless given; n < 1 is the control).
   With Q > 0 only phi(t) = t^Q.
   Prints the number of choices, how many are below -1e-10, and the smallest value with its strengths. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static const int G[3][9][2] = {
    {{0,2},{0,3},{0,4},{1,2},{2,3},{3,4},{4,1}},                 /* hub 0, rim 1-2-3-4, spoke 01 missing */
    {{2,0},{2,3},{2,4},{2,1},{0,3},{3,4},{4,1}},                 /* hub 2, rim 0-3-4-1, rim bond 01 missing */
    {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}};
static const int B[3] = {7, 7, 9};          /* number of bonds; the first four are a spanning tree */
static const double V7[] = {0.01, 0.1, 0.3, 0.55, 0.8, 0.93, 0.99, 0.999}, V9[] = {0.03, 0.4, 0.8, 0.98};
typedef struct { double g, w; } P;
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    int G0 = atoi(argv[1]), m = B[G0], f = m - 4, np = 1 << f, nv = m == 7 ? 8 : 4; double n = argc > 2 ? atof(argv[2]) : 1, Q = argc > 3 ? atof(argv[3]) : 0;
    const double *V = m == 7 ? V7 : V9; long total = 1, bad = 0; for (int i = 0; i < m; i++) total *= nv;
    int sp[16][9], s0x[16];
    for (int s = 0; s < 16; s++) {
        int v[5] = {1, 0, 0, 0, 0}; for (int i = 1; i < 5; i++) v[i] = s >> (i - 1) & 1 ? -1 : 1;
        for (int e = 0; e < m; e++) sp[s][e] = v[G[G0][e][0]] * v[G[G0][e][1]];
        s0x[s] = v[1];
    }
    double low = 9, lowu[9] = {0};
    for (long id = 0; id < total; id++) {
        double u[9]; long r = id; for (int e = 0; e < m; e++) u[e] = V[r % nv], r /= nv;
        double tree[16]; for (int s = 0; s < 16; s++) { tree[s] = 1.0 / 16; for (int e = 0; e < 4; e++) tree[s] *= 1 + sp[s][e] * u[e]; }
        P p[32]; double W = 0;
        for (int k = 0; k < np; k++) {
            double z = 0, y = 0;
            for (int s = 0; s < 16; s++) { double t = tree[s]; for (int e = 0; e < f; e++) t *= 1 + (k >> e & 1 ? -1 : 1) * sp[s][e + 4] * u[e + 4]; z += t; y += s0x[s] * t; }
            p[k].w = n == 1 ? z : pow(z, n); p[k].g = fabs(y / z); W += p[k].w;
        }
        if (Q > 0) {
            double v = 0, d = 0; for (int i = 0; i < np; i++) { double t = pow(p[i].g / 1e-3, Q); v += (p[i].w * np / W - 1) * t; d += t; }
            v /= d; if (v < -1e-10) bad++;
            if (v < low) { low = v; for (int e = 0; e < m; e++) lowu[e] = u[e]; }
            continue;
        }
        for (int i = 1; i < np; i++) { P x = p[i]; int j = i; while (j && p[j - 1].g < x.g) p[j] = p[j - 1], j--; p[j] = x; }
        double w = 0, v = 0, d = 0, here = 9;
        for (int i = 0; i < np; i++) {
            double next = i + 1 < np ? p[i + 1].g : 0, gap = p[i].g - next; w += p[i].w * np / W - 1; v += w * gap; d += (i + 1) * gap;
            if (d > 1e-7 && v / d < here) here = v / d;
        }
        if (here < -1e-10) bad++;
        if (here < low) { low = here; for (int e = 0; e < m; e++) lowu[e] = u[e]; }
    }
    printf("graph %d n %.2f Q %.2f: %ld choices, %ld below -1e-10, smallest %+.3e at", G0, n, Q, total, bad, low);
    for (int e = 0; e < m; e++) printf(" %d%d:%.3f", G[G0][e][0], G[G0][e][1], lowu[e]); printf("\n");
}
