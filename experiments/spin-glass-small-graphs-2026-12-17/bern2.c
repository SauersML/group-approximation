/* bern2.c R K TRIALS SEED [ctl] : as bern.c, but every signed direction except h is present; K random steps stay variables, the others get random strengths.
   Floating point with an error bound: the same computation with absolute values runs beside it; a coefficient counts as
   negative if it is below -1e-11 times its bound, as unclear if it is within that bound and not zero.
   R = 2 or 3 with K <= 4, R = 4 with K <= 3.  ctl: pairs outside {0,1,2,3} get a minus sign (known to be false). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int R, n, K, D, N, st[4], used, V[32], E[32], fixd[32]; static double U[32];
typedef struct { double c[16]; } L;
static L nu[16], mu[16]; static double *g;
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static void mul(double *f, int deg, const L *a, int sg, const L *b) {       /* f times (a + sg b); sg = 2: a + b as the bound for a - b */
    double c[16]; for (int m = 0; m < 1 << K; m++) c[m] = sg == 2 ? a->c[m] + b->c[m] : a->c[m] + (sg ? sg * b->c[m] : 0);
    memset(g, 0, N * sizeof(double)); int e[4];
    for (e[0] = 0; e[0] <= deg; e[0]++) for (e[1] = 0; e[1] <= (K > 1 ? deg : 0); e[1]++)
    for (e[2] = 0; e[2] <= (K > 2 ? deg : 0); e[2]++) for (e[3] = 0; e[3] <= (K > 3 ? deg : 0); e[3]++) {
        int p = 0; for (int i = 0; i < K; i++) p += e[i] * st[i];
        if (f[p] == 0) continue;
        for (int m = 0; m < 1 << K; m++) if (c[m] != 0) { int q = p; for (int i = 0; i < K; i++) if (m >> i & 1) q += st[i]; g[q] += f[p] * c[m]; }
    }
    memcpy(f, g, N * sizeof(double));
}
static void walk(L *z, int sgn) {
    memset(z, 0, n * sizeof(L)); z[0].c[0] = 1; int have = 1;
    for (int i = 0; i < used; i++) {
        L y[16]; memset(y, 0, sizeof y); int e = sgn ? E[i] : 1;
        for (int w = 0; w < n; w++) for (int m = 0; m < have; m++) {
            double c = z[w].c[m]; if (c == 0) continue;
            if (fixd[i]) { y[w].c[m] += (1 + U[i]) / 2 * c; y[w ^ V[i]].c[m] += e * (1 - U[i]) / 2 * c; }
            else { y[w].c[m] += c; y[w].c[m | have] += c / 2; y[w ^ V[i]].c[m | have] += e * c / 2; }
        }
        memcpy(z, y, n * sizeof(L)); if (!fixd[i]) have *= 2;
    }
}
int main(int argc, char **argv) {
    if (argc < 5) return 1;
    R = atoi(argv[1]); K = atoi(argv[2]); int trials = atoi(argv[3]), ctl = argc > 5; srandom(atoi(argv[4]));
    if (R < 2 || R > 4 || K < 1 || K > (R == 4 ? 3 : 4)) return 1;
    n = 1 << R; D = 5 + 3 * (n / 2 - 1) + 1; N = 1; for (int i = 0; i < K; i++) st[i] = N, N *= D;
    double *f = malloc(N * sizeof(double)), *tot = malloc(N * sizeof(double)), *bound = malloc(N * sizeof(double)); g = malloc(N * sizeof(double));
    long neg = 0, unclear = 0, pos = 0; int badtrials = 0; double worst = 0;
    for (int t = 0; t < trials; t++) {
        used = 0; for (int v = 2; v < n; v++) for (int s = 1; s >= -1; s -= 2) { V[used] = v; E[used] = s; fixd[used] = 1; double z = rnd(); U[used++] = z < 0.35 ? 1 : z < 0.5 ? 0.02 * rnd() : rnd(); }
        for (int i = 0; i < K; ) { int j = random() % used; if (fixd[j]) { fixd[j] = 0; i++; } }
        walk(nu, 0); walk(mu, 1);
        memset(tot, 0, N * sizeof(double)); memset(bound, 0, N * sizeof(double));
        for (int w = 0; w < n; w += 2) for (int part = 0; part < 2; part++) for (int ab = 0; ab < 2; ab++) {
            memset(f, 0, N * sizeof(double)); f[0] = 1; int d = 0;
            mul(f, d++, &nu[w], ab ? 2 : -1, &nu[w ^ 1]);
            int x = part ? w ^ 1 : w; const L *a = ab ? &nu[x] : &mu[x], *b = &nu[x ^ 1];      /* |mu| <= nu, so nu bounds the rounding too */
            for (int i = 0; i < 2; i++) { mul(f, d++, a, 0, a); mul(f, d++, b, 0, b); }
            for (int v = 0; v < n; v += 2) if (v != w) { mul(f, d++, &nu[v], 0, &nu[v]); mul(f, d++, &nu[v ^ 1], 0, &nu[v ^ 1]); mul(f, d++, &nu[v], 1, &nu[v ^ 1]); }
            double sg = (part ? -1 : 1) * (ctl && (w & 4) ? -1 : 1);
            for (int i = 0; i < N; i++) if (ab) bound[i] += f[i]; else tot[i] += sg * f[i];
        }
        int here = 0;
        for (int i = 0; i < N; i++) {
            double e = 1e-11 * bound[i];
            if (tot[i] < -e) { neg++; here = 1; if (tot[i] / bound[i] < worst) worst = tot[i] / bound[i]; }
            else if (tot[i] > e) pos++;
            else if (tot[i] != 0) unclear++;
        }
        badtrials += here;
        if (here && badtrials <= 3) { printf("  negative:"); for (int i = 0; i < used; i++) if (!fixd[i]) printf(" %d%c:var", V[i], E[i] > 0 ? '+' : '-'); else if (U[i] < 1) printf(" %d%c:%.4f", V[i], E[i] > 0 ? '+' : '-', U[i]); printf("\n"); }
    }
    printf("R %d, %d variables, %d trials%s: %d trials with a negative coefficient; %ld positive, %ld unclear, %ld negative, worst %.2e of its bound\n", R, K, trials, ctl ? " (control)" : "", badtrials, pos, unclear, neg, worst);
}
