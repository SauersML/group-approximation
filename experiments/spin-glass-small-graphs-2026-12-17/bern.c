/* bern.c MODE K [all | ctl] : T_0 with all denominators cleared, as a polynomial in u_i and 1 - u_i; are all coefficients >= 0 ?
   V = (Z/2)^3, h = 1.  For each pair {w, w+h}:  term = (nu - nu_h)(M^2 nu_h^2 - M_h^2 nu^2), denominator = nu nu_h (nu + nu_h).
   T_0 * product of the four denominators = 2 * sum over pairs of term * the other three denominators : degree 14 in every step.
   Exact in whole numbers of 128 bits: K <= 4 steps (each step: stay = 2U + W, move = W, with U = u, W = 1 - u; sum of coefficients <= 4^(14 K) = 2^112).
   MODE 0: one of the K steps is (s,-), s = 2, the others have sign +.   MODE 1: every choice of signed steps.   Only sets that generate V.
   ctl: control, the pairs outside {0,1,2,3} get a minus sign; that sum is known to become negative. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define D 15
static int K, N, st[4], ctl;
static int V[8], E[8];
typedef struct { I c[16]; } L;                 /* multilinear: bit i set = W_i, else U_i */
static L nu[8], mu[8];
static void lin(L *z, const L *a, int s, const L *b) { for (int i = 0; i < 1 << K; i++) z->c[i] = a->c[i] + s * b->c[i]; }
static void mul(I *f, int deg, const L *a) {       /* f of degree deg in each step, index = exponents of W; in place, from the top down */
    static I g[D * D * D * D]; memset(g, 0, N * sizeof(I));
    int e[4];
    for (e[0] = 0; e[0] <= (K > 0 ? deg : 0); e[0]++) for (e[1] = 0; e[1] <= (K > 1 ? deg : 0); e[1]++)
    for (e[2] = 0; e[2] <= (K > 2 ? deg : 0); e[2]++) for (e[3] = 0; e[3] <= (K > 3 ? deg : 0); e[3]++) {
        int p = 0; for (int i = 0; i < K; i++) p += e[i] * st[i];
        if (!f[p]) continue;
        for (int m = 0; m < 1 << K; m++) if (a->c[m]) { int q = p; for (int i = 0; i < K; i++) if (m >> i & 1) q += st[i]; g[q] += f[p] * a->c[m]; }
    }
    memcpy(f, g, N * sizeof(I));
}
static void walk(L *z, int sgn) {
    memset(z, 0, 8 * sizeof(L)); z[0].c[0] = 1; int have = 1;
    for (int i = 0; i < K; i++) {
        L y[8]; memset(y, 0, sizeof y);
        for (int w = 0; w < 8; w++) for (int m = 0; m < have; m++) {
            I c = z[w].c[m]; if (!c) continue;
            y[w].c[m] += 2 * c; y[w].c[m | have] += c; y[w ^ V[i]].c[m | have] += (sgn ? E[i] : 1) * c;
        }
        memcpy(z, y, sizeof y); have *= 2;
    }
}
static int run(int show) {
    static I tot[D * D * D * D], f[D * D * D * D];
    memset(tot, 0, sizeof tot); walk(nu, 0); walk(mu, 1);
    for (int w = 0; w < 8; w += 2) for (int part = 0; part < 2; part++) {
        memset(f, 0, sizeof f); f[0] = part ? -1 : 1; int d = 0; L x;
        lin(&x, &nu[w], -1, &nu[w ^ 1]); mul(f, d++, &x);
        const L *a = part ? &mu[w ^ 1] : &mu[w], *b = part ? &nu[w] : &nu[w ^ 1];
        mul(f, d++, a); mul(f, d++, a); mul(f, d++, b); mul(f, d++, b);
        for (int v = 0; v < 8; v += 2) if (v != w) { mul(f, d++, &nu[v]); mul(f, d++, &nu[v ^ 1]); lin(&x, &nu[v], 1, &nu[v ^ 1]); mul(f, d++, &x); }
        for (int i = 0; i < N; i++) tot[i] += ctl && (w & 4) ? -f[i] : f[i];
    }
    int neg = 0, pos = 0, at = 0; I low = 0;
    for (int i = 0; i < N; i++) { if (tot[i] < 0) { neg++; if (tot[i] < low) low = tot[i], at = i; } else if (tot[i] > 0) pos++; }
    if (show || neg) {
        for (int i = 0; i < K; i++) printf("%d%c ", V[i], E[i] > 0 ? '+' : '-');
        printf(": %d positive, %d negative", pos, neg);
        if (neg) { printf(", lowest %.3e at powers of 1-u:", (double)low); for (int i = 0; i < K; i++) printf(" %d", at / st[i] % D); }
        printf("\n");
    }
    return neg > 0;
}
int main(int argc, char **argv) {
    if (argc < 3) return 1;
    int mode = atoi(argv[1]), show = argc > 3 && !strcmp(argv[3], "all"), sets = 0, bad = 0; K = atoi(argv[2]);
    ctl = argc > 3 && !strcmp(argv[3], "ctl");
    if (K < 2 || K > 4) return 1;
    N = 1; for (int i = 0; i < K; i++) st[i] = N, N *= D;
    for (int c = 0; c < 1 << 12; c++) {
        if (__builtin_popcount(c) != K) continue;
        int n = 0, minus = 0, okay = 1;
        for (int i = 0; i < 12; i++) if (c >> i & 1) { V[n] = 2 + i / 2; E[n] = i & 1 ? -1 : 1; if (E[n] < 0) { minus++; if (mode == 0 && V[n] != 2) okay = 0; } n++; }
        if (!okay || !minus) continue;
        int span = 1; for (int i = 0; i < K; i++) { int t = 0; for (int w = 0; w < 8; w++) if (span >> w & 1) t |= 1 << (w ^ V[i]); span |= t; }
        if (span != 255) continue;
        sets++; bad += run(show);
    }
    printf("mode %d, %d steps: %d sets, %d with a negative coefficient\n", mode, K, sets, bad);
}
