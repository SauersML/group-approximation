/* peredge.c "01 02 12 ..." : exact, a separate variable tau_e = u_e^2 for every edge, points 0 and 1 marked, at most 7 edges and 3 independent cycles.
   Signs modulo relabelling form the group of classes c; Z_c, N_c as in exact_pm.py.  With F = prod_c Z_c^2 (depends on tau only):
     COMP : (E N^2 / E Z^2 - E N^2/Z^2) * E Z^2 * F
     ETA h: (E N^2 - E N(x)^2 Z(h x)^2 / Z(x)^2) * F        for each sign pattern h that is not trivial; COMP is the mean of these over all h
   Each is written in the products  prod_e tau_e^i (1 - tau_e)^(d-i).  Printed: number of coefficients > 0, < 0, and for the negative ones the
   smallest value of the polynomial on random points (long double), to see whether the statement itself fails.
   The mean over the classes is taken by keeping only monomials that are even in every u_e.  64-bit integers for products, 128-bit for the last step. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 LL;
static int k, cyc, d, ea[8], eb[8], evs[8], odd[64], ne, no, par[128]; static long st[9], size;
static int bits(int x) { return __builtin_popcount(x); }
static long off(int s) { long o = 0; for (int e = 0; e < k; e++) if (s >> e & 1) o += st[e]; return o; }
/* dst += sg * x_C * src */
static void addmul(ll *dst, const ll *src, int C, int sg) {
    for (int p = 0; p < ne; p++) {
        int s = evs[p]; long o = off(s & C); ll *q = dst + size * par[s ^ C]; const ll *r = src + size * p;
        for (long i = 0; i + o < size; i++) if (r[i]) q[i + o] += sg * r[i];
    }
}
static ll *mulZ(ll *a, int neg) { ll *b = calloc(size * ne, sizeof(ll)); for (int j = 0; j < ne; j++) addmul(b, a, evs[j], bits(evs[j] & neg) & 1 ? -1 : 1); free(a); return b; }
static ll *copy(const ll *a) { ll *b = malloc(size * ne * sizeof(ll)); memcpy(b, a, size * ne * sizeof(ll)); return b; }
/* parity-0 part times sum over S in list of tau^S */
static ll *mulT(const ll *a, const int *L, int n) {
    ll *b = calloc(size, sizeof(ll));
    for (int j = 0; j < n; j++) { long o = off(L[j]); for (long i = 0; i + o < size; i++) b[i + o] += a[i]; }
    return b;
}
static double rnd(void) { return (random() + 0.5) / 2147483648.0; }
static void report(const char *name, const ll *P) {
    LL *b = malloc(size * sizeof(LL)); for (long i = 0; i < size; i++) b[i] = P[i];
    for (int e = 0; e < k; e++)                     /* c_i = sum_{j<=i} binom(d-j, i-j) p_j  along each axis */
        for (long i = 0; i < size; i++) if (i / st[e] % (d + 1) == 0) {
            LL v[20]; for (int j = 0; j <= d; j++) v[j] = b[i + j * st[e]];
            for (int t = 0; t <= d; t++) { LL s = 0, c = 1; for (int j = t; j >= 0; j--) { s += c * v[j]; c = c * (d - j + 1) / (t - j + 1); } b[i + t * st[e]] = s; }
        }
    long pos = 0, neg = 0, at = -1; LL mn = 0;
    for (long i = 0; i < size; i++) { pos += b[i] > 0; neg += b[i] < 0; if (b[i] < mn) { mn = b[i]; at = i; } }
    printf("%-10s positive %8ld negative %8ld", name, pos, neg);
    if (neg) {
        printf("  most negative %.3Lg at", (long double)mn); for (int e = 0; e < k; e++) printf(" %ld", at / st[e] % (d + 1));
        long double worst = 1e30L;
        for (int r = 0; r < 300; r++) {
            long double t[8]; for (int e = 0; e < k; e++) t[e] = 1 / (1 + expl(8 * rnd() - 4));
            long double pw[8][20], s = 0, q = 0;
            for (int e = 0; e < k; e++) { long double c = 1; for (int i = 0; i <= d; i++) { pw[e][i] = powl(t[e], i) * powl(1 - t[e], d - i); (void)c; } }
            for (long i = 0; i < size; i++) if (b[i]) { long double w = b[i]; for (int e = 0; e < k; e++) w *= pw[e][i / st[e] % (d + 1)]; s += w; q += fabsl(w); }
            if (s / q < worst) worst = s / q;
        }
        printf("  smallest value/size on 300 random points %.3Lg", worst);
    }
    puts(""); fflush(stdout); free(b);
}
int main(int argc, char **argv) {
    int n = 0; for (char *p = argv[1]; *p; p++) if (*p >= '0' && p[1] >= '0') { ea[k] = *p - '0'; eb[k++] = p[1] - '0'; p++; if (eb[k-1] >= n) n = eb[k-1] + 1; }
    for (int s = 0; s < 1 << k; s++) {
        int g = 0; for (int e = 0; e < k; e++) if (s >> e & 1) g ^= 1 << ea[e] ^ 1 << eb[e];
        if (!g) { if (ne == 8) return puts("too many cycles"), 1; par[s] = ne; evs[ne++] = s; }
        if (g == 3) odd[no++] = s;
    }
    while (1 << cyc < ne) cyc++;
    d = ne + 1; size = 1; for (int e = 0; e < k; e++) { st[e] = size; size *= d + 1; }
    printf("edges %s: %d cycles, degree %d in each tau, %ld coefficients\n", argv[1], cyc, d, size);
    if (size * ne * 8 > 200000000L) return puts("too large"), 1;
    int cls[8], nc = 0, seen[256] = {0};            /* one sign pattern for each class */
    for (int neg = 0; neg < 1 << k; neg++) { int key = 0; for (int j = 0; j < ne; j++) key |= (bits(evs[j] & neg) & 1) << j; if (!seen[key]) { seen[key] = 1; cls[nc++] = neg; } }
    ll *base = calloc(size * ne, sizeof(ll)), *one = calloc(size * ne, sizeof(ll)); one[0] = 1;
    for (int i = 0; i < no; i++) for (int j = 0; j < no; j++) base[size * par[odd[i] ^ odd[j]] + off(odd[i] & odd[j])]++;
    for (int c = 1; c < nc; c++) for (int r = 0; r < 2; r++) { base = mulZ(base, cls[c]); one = mulZ(one, cls[c]); }
    one = mulZ(mulZ(one, 0), 0);
    for (long i = size; i < size * ne; i++) if (one[i]) return puts("F is not even: bug"), 1;
    ll *AF = mulT(one, odd, no), *BG = mulT(base, evs, ne), *P = malloc(size * sizeof(ll));
    free(one);
    for (long i = 0; i < size; i++) P[i] = AF[i] - BG[i];
    report("COMP", P);
    for (int c = 1; c < nc; c++) {
        ll *w = mulZ(mulZ(copy(base), cls[c]), cls[c]); char name[40] = "ETA flips";
        for (long i = 0; i < size; i++) P[i] = AF[i] - w[i];
        free(w); int l = 4; for (int e = 0; e < k; e++) if (cls[c] >> e & 1) l += sprintf(name + l, "%d%d.", ea[e], eb[e]);
        report(name, P);
    }
}
