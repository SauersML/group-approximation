/* Pure mathematics: scale-to-scale map for sealing probabilities. Made-up random data only.
 *
 * Units: the annulus is A = [-3,3]^2 minus (-1,1)^2, the disc has radius 10 = R lattice
 * steps, so one unit is u = R/10. A strand is a piece of a walk in D(0,10) that hits
 * D(0,5). Only its part after the first hit of D(0,5) can meet A or the small discs used
 * here, so a strand is a walk from a uniform point of |z| = 5 to the exit from D(0,10).
 * V = least number of marked edges on a closed dual curve in A around the hole
 *   = largest number of edge-disjoint paths in the marked graph from hole to outside.
 *
 * front flow R N samples vmax seed
 *    prints how often V = 0, 1, ..., vmax, and V > vmax
 * front map R m pool samples seed FILE...
 *    boxes of half side s = 1/m with centres 2 s Z^2; N_j = number of strands that box j
 *    sees (pieces in D(z,10s) that hit D(z,5s)). Box j is bad with probability q(N_j).
 *    F(q)(N) = chance that N strands leave no circuit of good boxes around the hole.
 *    FILEs are outputs of "flow"; start q(N) = P(V > v), then q -> F(q) again and again.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t s4[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t next(void) {
    uint64_t r = s4[0] + s4[3], t = s4[1] << 17;
    s4[2] ^= s4[0]; s4[3] ^= s4[1]; s4[1] ^= s4[2]; s4[0] ^= s4[3]; s4[2] ^= t; s4[3] = rotl(s4[3], 45);
    return r;
}
static uint64_t sm(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static double uni(void) { return (next() >> 11) * 0x1.0p-53; }
static void *need(size_t n) { void *p = calloc(n, 1); if (!p) { fprintf(stderr, "no memory\n"); exit(3); } return p; }
static const int DX[4] = {1, -1, 0, 0}, DY[4] = {0, 0, 1, -1};
static int iabs(int a) { return a < 0 ? -a : a; }
static int norm(int x, int y) { x = iabs(x); y = iabs(y); return x > y ? x : y; }
static void start(int R, int *x, int *y) {
    double t = 2 * acos(-1.0) * uni();
    *x = (int)lround(R / 2.0 * cos(t)); *y = (int)lround(R / 2.0 * sin(t));
}

/* ---------- flow ---------- */
static int flow(int argc, char **argv) {
    if (argc < 7) return 2;
    const int R = atoi(argv[2]), N = atoi(argv[3]), S = atoi(argv[4]), vmax = atoi(argv[5]);
    const int u = R / 10, o = 3 * u, w = 2 * o + 1;
    const size_t area = (size_t)w * w;
    const int step[4] = {w, -w, 1, -1};
    uint8_t *mark = need(area), *used = need(area), *from = need(area);
    int *stack = need(area * sizeof *stack);
    long *hist = need((vmax + 2) * sizeof *hist);
    for (int k = 0; k < S; k++) {
        memset(mark, 0, area); memset(used, 0, area);
        for (int p = 0; p < N; p++) {
            int x, y; start(R, &x, &y);
            uint64_t bits = 0; int left = 0;
            while ((long)x * x + (long)y * y < (long)R * R) {
                if (!left) { bits = next(); left = 32; }
                int d = bits & 3; bits >>= 2; left--;
                int a = x + DX[d], b = y + DY[d], n0 = norm(x, y), n1 = norm(a, b);
                if (n0 >= u && n1 >= u && n0 <= o && n1 <= o) {
                    size_t v = (size_t)(x + o) * w + (y + o);
                    mark[v] |= 1 << d; mark[v + step[d]] |= 1 << (d ^ 1);
                }
                x = a; y = b;
            }
        }
        int V = 0;
        while (V <= vmax) {
            memset(from, 255, area);
            size_t top = 0; long end = -1;
            for (int a = -u; a <= u; a++) for (int e = -1; e <= 1; e += 2) {
                size_t v1 = (size_t)(a + o) * w + (e * u + o), v2 = (size_t)(e * u + o) * w + (a + o);
                if (from[v1] == 255 && mark[v1]) { from[v1] = 4; stack[top++] = (int)v1; }
                if (from[v2] == 255 && mark[v2]) { from[v2] = 4; stack[top++] = (int)v2; }
            }
            while (top && end < 0) {
                int v = stack[--top];
                for (int d = 0; d < 4; d++) {
                    if (!(mark[v] >> d & 1) || (used[v] >> d & 1)) continue;
                    int z = v + step[d];
                    if (from[z] != 255) continue;
                    from[z] = d;
                    if (norm(z / w - o, z % w - o) == o) { end = z; break; }
                    stack[top++] = z;
                }
            }
            if (end < 0) break;
            for (long z = end; from[z] != 4;) {
                int d = from[z]; long v = z - step[d];
                if (used[z] >> (d ^ 1) & 1) used[z] &= ~(1 << (d ^ 1)); else used[v] |= 1 << d;
                z = v;
            }
            V++;
        }
        hist[V]++;
    }
    printf("flow R=%d N=%d samples=%d vmax=%d :", R, N, S, vmax);
    for (int v = 0; v <= vmax + 1; v++) printf(" %ld", hist[v]);
    printf("\n");
    return 0;
}

/* ---------- map ---------- */
#define NV 22
static const int NS[NV] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 22, 26, 30, 36, 42, 50, 60};
#define NMAX 60
static int I, wb, inner;             /* boxes -I..I in both directions, |index| >= inner */
static int *todo; static uint8_t *bad, *seen;

static int blocked(void) {            /* bad boxes 4-connected from the inner to the outer ring? */
    int top = 0;
    memset(seen, 0, (size_t)wb * wb);
    for (int a = -inner; a <= inner; a++) for (int e = -1; e <= 1; e += 2) {
        int v1 = (a + I) * wb + e * inner + I, v2 = (e * inner + I) * wb + a + I;
        if (bad[v1] && !seen[v1]) { seen[v1] = 1; todo[top++] = v1; }
        if (bad[v2] && !seen[v2]) { seen[v2] = 1; todo[top++] = v2; }
    }
    while (top) {
        int v = todo[--top], i = v / wb - I, j = v % wb - I;
        if (norm(i, j) == I) return 1;
        for (int d = 0; d < 4; d++) {
            int a = i + DX[d], b = j + DY[d], z = (a + I) * wb + b + I;
            if (norm(a, b) < inner || norm(a, b) > I || seen[z] || !bad[z]) continue;
            seen[z] = 1; todo[top++] = z;
        }
    }
    return 0;
}

static int map(int argc, char **argv) {
    if (argc < 8) return 2;
    const int R = atoi(argv[2]), m = atoi(argv[3]), P = atoi(argv[4]), S = atoi(argv[5]);
    const double u = R / 10.0, s = u / m;            /* s in lattice steps */
    I = (int)floor((3.0 * m - 3) / 2 + 1e-9);        /* 2 s I <= 3 - 3 s */
    inner = (int)ceil((1.0 * m + 3) / 2 - 1e-9);     /* 2 s i >= 1 + 3 s */
    wb = 2 * I + 1;
    const size_t area = (size_t)wb * wb;
    uint8_t *pool = need(area * P);
    bad = need(area); seen = need(area); todo = need(area * sizeof *todo);
    const double in2 = 25 * s * s, out2 = 100 * s * s;
    const int gap = s / 2 < 1 ? 1 : (int)(s / 2);
    int *act = need(area * sizeof *act); uint8_t *on = need(area);
    double hit = 0, tot = 0, tot2 = 0;
    for (int p = 0; p < P; p++) {
        uint8_t *c = pool + area * p;
        int x, y, na = 0; start(R, &x, &y);
        int lx = 1 << 20, ly = 0;
        uint64_t bits = 0; int left = 0;
        memset(on, 0, area);
        while ((long)x * x + (long)y * y < (long)R * R) {
            if (iabs(x - lx) + iabs(y - ly) >= gap) {
                lx = x; ly = y;
                for (int k = 0; k < na;) {
                    double ex = (act[k] / wb - I) * 2 * s - x, ey = (act[k] % wb - I) * 2 * s - y;
                    if (ex * ex + ey * ey >= out2) { on[act[k]] = 0; act[k] = act[--na]; } else k++;
                }
                int i0 = (int)ceil((x - 5 * s) / (2 * s)), i1 = (int)floor((x + 5 * s) / (2 * s));
                int j0 = (int)ceil((y - 5 * s) / (2 * s)), j1 = (int)floor((y + 5 * s) / (2 * s));
                if (i0 < -I) i0 = -I;
                if (i1 > I) i1 = I;
                if (j0 < -I) j0 = -I;
                if (j1 > I) j1 = I;
                for (int i = i0; i <= i1; i++) for (int j = j0; j <= j1; j++) {
                    if (norm(i, j) < inner) continue;
                    int v = (i + I) * wb + j + I;
                    if (on[v]) continue;
                    double ex = i * 2 * s - x, ey = j * 2 * s - y;
                    if (ex * ex + ey * ey < in2) { on[v] = 1; act[na++] = v; if (c[v] < 255) c[v]++; }
                }
            }
            if (!left) { bits = next(); left = 32; }
            int d = bits & 3; bits >>= 2; left--;
            x += DX[d]; y += DY[d];
        }
        int v = (2 * inner > I ? I : 2 * inner) ; v = (v + I) * wb + I;   /* one test box */
        hit += c[v] > 0; tot += c[v]; tot2 += (double)c[v] * c[v];
    }
    printf("map R=%d m=%d boxes %d..%d pool %d; test box: hit %.4f mean %.4f second moment %.3f\n",
           R, m, inner, I, P, hit / P, tot / P, tot2 / P);
    /* configurations: sums of N pool strands, each with a random symmetry of the square */
    uint8_t *cfg = need(area * S * NV);
    int *sym = need(area * 8 * sizeof *sym);
    for (int g = 0; g < 8; g++) for (int i = -I; i <= I; i++) for (int j = -I; j <= I; j++) {
        int a = g & 1 ? -i : i, b = g & 2 ? -j : j;
        if (g & 4) { int t = a; a = b; b = t; }
        sym[g * area + (i + I) * wb + j + I] = (a + I) * wb + b + I;
    }
    for (int n = 0; n < NV; n++) for (int k = 0; k < S; k++) {
        uint8_t *c = cfg + area * ((size_t)n * S + k);
        for (int p = 0; p < NS[n]; p++) {
            const uint8_t *q = pool + area * (next() % P); const int *g = sym + area * (next() & 7);
            for (size_t v = 0; v < area; v++) { int t = c[v] + q[g[v]]; c[v] = t > 255 ? 255 : t; }
        }
    }
    /* pure percolation: chance that boxes with more than M strands block, for N strands */
    printf("chance of no circuit of boxes with at most M strands\n   N  M=1     2     3     4     6     8    12    16    24    32    48\n");
    static const int MS[11] = {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48};
    for (int n = 0; n < NV; n++) {
        printf("%4d", NS[n]);
        for (int t = 0; t < 11; t++) {
            int k1 = 0;
            for (int k = 0; k < S; k++) {
                const uint8_t *c = cfg + area * ((size_t)n * S + k);
                for (size_t v = 0; v < area; v++) bad[v] = c[v] > MS[t];
                k1 += blocked();
            }
            printf(" %.3f", (double)k1 / S);
        }
        printf("\n");
    }
    /* start values from the flow files */
    static double tail[NMAX + 1][512]; int have[NMAX + 1] = {0}, vtop = 511;
    for (int f = 7; f < argc; f++) {
        FILE *in = fopen(argv[f], "r"); if (!in) { fprintf(stderr, "cannot open %s\n", argv[f]); return 5; }
        int r, N, sa, vm;
        while (fscanf(in, " flow R=%d N=%d samples=%d vmax=%d :", &r, &N, &sa, &vm) == 4) {
            double sum = 0; static long h[513];
            for (int v = 0; v <= vm + 1; v++) if (fscanf(in, "%ld", &h[v]) != 1) return 6;
            for (int v = vm; v >= 0; v--) { sum += h[v + 1]; if (N <= NMAX) tail[N][v] = (sum + 1) / (sa + 1); }
            if (N <= NMAX) have[N] = 1;
            if (vm < vtop) vtop = vm;
        }
        fclose(in);
    }
    static const int BL[3] = {1, 5, 10};
    static const int V0[7] = {2, 4, 8, 16, 32, 64, 128};
    for (int b = 0; b < 3; b++) for (int t = 0; t < 7; t++) {
        if (V0[t] > vtop) continue;
        double q[256];
        q[0] = 0;
        for (int N = 1; N < 256; N++) q[N] = 1;
        for (int N = 1; N <= NMAX; N++) {             /* linear between measured N, 1 beyond */
            int lo = N, hi = N;
            while (lo > 0 && !have[lo]) lo--;
            while (hi <= NMAX && !have[hi]) hi++;
            if (hi > NMAX) continue;
            double ql = lo ? tail[lo][V0[t]] : 0, qh = tail[hi][V0[t]];
            q[N] = hi == lo ? qh : ql + (qh - ql) * (N - lo) / (hi - lo);
        }
        printf("\nblock %d, start v=%d\nstep   N:", BL[b], V0[t]);
        for (int n = 0; n < NV; n++) printf(" %5d", NS[n]);
        printf("\n%4d     ", 0);
        for (int n = 0; n < NV; n++) printf(" %.3f", q[NS[n]]);
        printf("\n");
        for (int it = 1; it <= 24; it++) {
            double f[NV];
            for (int n = 0; n < NV; n++) {
                int k1 = 0;
                for (int k = 0; k < S; k++) {
                    const uint8_t *c = cfg + area * ((size_t)n * S + k);
                    static double U[4096]; int nb = wb / BL[b] + 2, ox = next() % BL[b], oy = next() % BL[b];
                    if (BL[b] > 1) for (int z = 0; z < nb * nb && z < 4096; z++) U[z] = uni();
                    for (int i = 0; i < wb; i++) for (int j = 0; j < wb; j++) {
                        int v = i * wb + j; double p = q[c[v]];
                        if (p <= 0) { bad[v] = 0; continue; }
                        if (p >= 1) { bad[v] = 1; continue; }
                        double r = BL[b] > 1 ? U[(i + ox) / BL[b] * nb + (j + oy) / BL[b]] : uni();
                        bad[v] = r < p;
                    }
                    k1 += blocked();
                }
                f[n] = (k1 + 1.0) / (S + 1.0);        /* never exactly 0 */
            }
            for (int N = 1; N <= NMAX; N++) {
                int hi = 0; while (NS[hi] < N) hi++;
                q[N] = NS[hi] == N ? f[hi] : f[hi - 1] + (f[hi] - f[hi - 1]) * (N - NS[hi - 1]) / (NS[hi] - NS[hi - 1]);
            }
            if (it <= 6 || it % 6 == 0) {
                printf("%4d     ", it);
                for (int n = 0; n < NV; n++) printf(" %.3f", f[n]);
                printf("\n");
            }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    int isflow = !strcmp(argv[1], "flow");
    if (argc < (isflow ? 7 : 8)) { fprintf(stderr, "see the head of front.c\n"); return 2; }
    uint64_t seed = strtoull(argv[6], 0, 10);
    for (int i = 0; i < 4; i++) s4[i] = sm(&seed);
    return isflow ? flow(argc, argv) : map(argc, argv);
}
