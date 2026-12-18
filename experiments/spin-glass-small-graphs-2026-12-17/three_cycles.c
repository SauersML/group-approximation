/* three_cycles.c GRAPH [ctl] : exact.  Mean of g^2 for planted signs minus mean for fair signs, g = <s_0 s_1>, for the five graphs that become
   3-connected with four independent cycles when the bond 01 is added:
   0, 1: wheel with four spokes without a spoke / without a rim bond (7 bonds);  2, 3: prism without a rung / without a side of a triangle;
   4: K_3,3 without a bond (8 bonds each).
   With t_e = u_e^2 the difference times the product of all Zhat_f^2 (8 classes f of sign patterns) is, up to the factor 1/8,
        P(t) = sum_f N_f^2 (Zhat_f - 1) prod_(f' != f) Zhat_f'^2 ,
   a polynomial with whole coefficients of degree at most 8 in each variable t_e.  It is evaluated at u_e = 0..8 modulo two primes and written
   in the products t^i (1-t)^(8-i) for every variable.  If no coefficient is negative, the inequality is proved for all strengths.
   The coefficients are below 2^107 in absolute value and the product of the primes is above 2^121, so agreement of the two small residues is exact.
   ctl: 10 Zhat_f - 11 in place of Zhat_f - 1, which is false and must show negative coefficients. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U; typedef unsigned __int128 W;
enum { D = 9 };
static int M, NN, TR;          /* bonds, 9^M, size of the spanning tree = first bonds */
static const int G[5][8][2] = {
    {{0,2},{0,3},{0,4},{1,2},{2,3},{3,4},{4,1}},
    {{2,0},{2,3},{2,4},{2,1},{0,3},{3,4},{4,1}},
    {{0,2},{0,3},{2,4},{3,5},{4,1},{2,3},{1,5},{4,5}},
    {{0,2},{1,2},{0,3},{1,4},{2,5},{3,4},{3,5},{4,5}},
    {{0,4},{0,5},{2,4},{2,1},{3,4},{2,5},{3,1},{3,5}}};
static const U PR[2] = {(1ull << 61) - 1, (1ull << 61) - 31};
static U p, K;
static U red(W x) { x = (x & ((1ull << 61) - 1)) + (x >> 61) * K; U r = (U)(x & ((1ull << 61) - 1)) + (U)(x >> 61) * K; return r >= p ? r - p : r; }          /* x below 2^126 */
static U mul(U a, U b) { return red((W)a * b); }
static U add(U a, U b) { U r = a + b; return r >= p ? r - p : r; }
static U sub(U a, U b) { return a >= b ? a - b : a + p - b; }
static U pw(U a, U e) { U r = 1; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
static int even[8], join[8], ne, nj, ctl;
static void sets(int g) {
    ne = nj = 0;
    for (int s = 0; s < 1 << M; s++) {
        int d[6] = {0}; for (int e = 0; e < M; e++) if (s >> e & 1) d[G[g][e][0]] ^= 1, d[G[g][e][1]] ^= 1;
        if (d[2] | d[3] | d[4] | d[5]) continue;
        if (!d[0] && !d[1]) even[s >> TR] = s, ne++; else if (d[0] && d[1]) join[s >> TR] = s, nj++;          /* place = its bonds outside the tree */
    }
    if (ne != 8 || nj != 8) { printf("sets: %d %d\n", ne, nj); exit(1); }
}
static void signs(U *x) {          /* x[f] = sum over k of (-1)^|k and f| x[k] */
    for (int b = 1; b < 8; b *= 2) for (int k = 0; k < 8; k++) if (!(k & b)) { U y = x[k], z = x[k | b]; x[k] = add(y, z); x[k | b] = sub(y, z); }
}
static U finish(U *z, U *n) {          /* from the products over the 8 even and the 8 joining sets to P */
    U pre[9], suf[9], r = 0;
    signs(z); signs(n);                /* now z[f], n[f] = Zhat_f, N_f; f: signs of the last three bonds, the others are a spanning tree */
    pre[0] = suf[8] = 1;
    for (int f = 0; f < 8; f++) pre[f + 1] = mul(pre[f], z[f]);
    for (int f = 7; f >= 0; f--) suf[f] = mul(suf[f + 1], z[f]);
    for (int f = 0; f < 8; f++) {
        U o = mul(n[f], mul(pre[f], suf[f + 1])), w = ctl ? sub(mul(10, z[f]), 11) : sub(z[f], 1);
        r = add(r, mul(mul(o, o), w));
    }
    return r;
}
static U part(int set, const int *u, int from, int to) { U r = 1; for (int e = from; e < to; e++) if (set >> e & 1) r = mul(r, u[e]); return r; }
static U value(const int *u) {          /* P at strengths u_e, whole numbers */
    U z[8], n[8]; for (int k = 0; k < 8; k++) z[k] = part(even[k], u, 0, M), n[k] = part(join[k], u, 0, M);
    return finish(z, n);
}
enum { LOW = 6561 };                    /* 9^4: the first four bonds */
static U tab[2][2][8][LOW];             /* even or joining; first four bonds or the rest; set; strengths */
static void tables(void) {
    for (int id = 0; id < LOW; id++) {
        int u[8], r = id; for (int e = 0; e < 4; e++) u[e] = u[e + 4] = r % D, r /= D;
        for (int k = 0; k < 8; k++) {
            tab[0][0][k][id] = part(even[k], u, 0, 4); tab[1][0][k][id] = part(join[k], u, 0, 4);
            tab[0][1][k][id] = part(even[k], u, 4, M); tab[1][1][k][id] = part(join[k], u, 4, M);
        }
    }
}
static U inv[D][D];
static void matrix(void) {
    U A[D][2 * D];
    for (int u = 0; u < D; u++) for (int i = 0; i < D; i++) { U t = (U)u * u; A[u][i] = mul(pw(t, i), pw(sub(1, t), D - 1 - i)); A[u][D + i] = u == i; }
    for (int c = 0; c < D; c++) {
        int q = c; while (!A[q][c]) q++;
        for (int j = 0; j < 2 * D; j++) { U t = A[c][j]; A[c][j] = A[q][j]; A[q][j] = t; }
        U v = pw(A[c][c], p - 2); for (int j = 0; j < 2 * D; j++) A[c][j] = mul(A[c][j], v);
        for (int r = 0; r < D; r++) if (r != c && A[r][c]) { U w = A[r][c]; for (int j = 0; j < 2 * D; j++) A[r][j] = sub(A[r][j], mul(w, A[c][j])); }
    }
    for (int i = 0; i < D; i++) for (int j = 0; j < D; j++) inv[i][j] = A[i][D + j];
}
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    int g = atoi(argv[1]); ctl = argc > 2; if (g < 0 || g > 4) return 1;
    M = g < 2 ? 7 : 8; TR = M - 3; NN = 1; for (int e = 0; e < M; e++) NN *= D;
    sets(g);
    U *v[2];
    for (int q = 0; q < 2; q++) {
        p = PR[q]; K = q ? 31 : 1; matrix(); v[q] = malloc((size_t)NN * sizeof(U));
        tables();
        for (int id = 0; id < NN; id++) {
            U z[8], n[8]; int a = id % LOW, b = id / LOW;
            for (int k = 0; k < 8; k++) z[k] = mul(tab[0][0][k][a], tab[0][1][k][b]), n[k] = mul(tab[1][0][k][a], tab[1][1][k][b]);
            v[q][id] = finish(z, n);
        }
        for (int st = 1; st < NN; st *= D) for (int id = 0; id < NN; id++) if (id / st % D == 0) {
            U x[D]; for (int i = 0; i < D; i++) x[i] = v[q][id + i * st];
            for (int i = 0; i < D; i++) { W s = 0; for (int j = 0; j < D; j++) s += (W)inv[i][j] * x[j]; v[q][id + i * st] = red(s); }
        }
        for (int k = 0; k < 3; k++) {          /* the degree: compare at strengths that are not nodes */
            int u[8]; for (int e = 0; e < M; e++) u[e] = 9 + (5 * k + 3 * e) % 11;
            U *c = malloc((size_t)NN / D * sizeof(U)), *from = v[q]; int len = NN;
            for (int e = M - 1; e >= 0; e--) { len /= D; U t = (U)u[e] * u[e];
                for (int i = 0; i < len; i++) { U s = 0; for (int j = 0; j < D; j++) s = add(s, mul(from[i + j * len], mul(pw(t, j), pw(sub(1, t), D - 1 - j)))); c[i] = s; } from = c; }
            if (c[0] != value(u)) { printf("degree check FAILED\n"); return 1; }
            free(c);
        }
    }
    long pos = 0, neg = 0, zero = 0, differ = 0; int64_t lo = 0, hi = 0; int at = 0;
    for (int id = 0; id < NN; id++) {
        int64_t x = v[0][id] > PR[0] / 2 ? -(int64_t)(PR[0] - v[0][id]) : (int64_t)v[0][id], y = v[1][id] > PR[1] / 2 ? -(int64_t)(PR[1] - v[1][id]) : (int64_t)v[1][id];
        if (x != y) { differ++; continue; }
        if (x > 0) pos++; else if (x < 0) neg++; else zero++;
        if (x < lo) lo = x, at = id;
        if (x > hi) hi = x;
    }
    printf("graph %d%s: %ld positive, %ld zero, %ld NEGATIVE, %ld undecided; smallest %lld, largest %lld", g, ctl ? " (control)" : "", pos, zero, neg, differ, (long long)lo, (long long)hi);
    if (neg) { printf(", smallest at"); for (int e = 0, r = at; e < M; e++, r /= D) printf(" %d", r % D); }
    printf("\n");
}
