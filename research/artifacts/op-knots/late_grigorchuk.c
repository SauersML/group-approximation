// Largest shelter for S = {a, b, c, d} inside the ball of radius r of Grigorchuk's group.
// An element is its permutation of the 256 words of length 8 (first g, then h: (g h)[x] = h[g[x]]).
// g is good in F if some f in F has (g s g^-1) f in F for all s. Bad g are thrown out until nothing changes.
// A test that failed once fails for ever, because F only shrinks: so each g keeps a pointer into the list of f.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define L 8
#define N 256
#define MAX 140000
#define HS (1 << 19)
typedef uint8_t perm[N];
static perm *P, S[4];
static uint8_t (*col)[MAX];
static int hs[HS], n, start[64], okf[MAX], okc[MAX][4], ptr[MAX];
static uint8_t alive[MAX];
static uint32_t *bits;
static const int X[3] = {255, 90, 37};

static uint32_t hash(const uint8_t *p) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < N; i += 8) { uint64_t w; memcpy(&w, p + i, 8); h = (h ^ w) * 0x9E3779B97F4A7C15ULL; h ^= h >> 29; }
    return (uint32_t)(h >> 7) & (HS - 1);
}
static int find(const uint8_t *p, int add) {
    uint32_t h = hash(p);
    while (hs[h]) { if (!memcmp(P[hs[h] - 1], p, N)) return hs[h] - 1; h = (h + 1) & (HS - 1); }
    if (!add) return -1;
    if (n == MAX) { puts("too many elements"); exit(0); }
    memcpy(P[n], p, N); hs[h] = n + 1; return n++;
}
static int act(char x, int t) {
    for (int i = 0; i < L; i++) {
        int b = 1 << (L - 1 - i);
        if (x == 'a') return t ^ b;
        if (!(t & b)) { if (x == 'd') return t; x = 'a'; }
        else x = x == 'b' ? 'c' : x == 'c' ? 'd' : 'b';
    }
    return t;
}
static double cpu(void) { return (double)clock() / CLOCKS_PER_SEC; }
static uint32_t key(const uint8_t *p) { return p[X[0]] | p[X[1]] << 8 | (uint32_t)p[X[2]] << 16; }

int main(int argc, char **argv) {
    int from = atoi(argv[1]), to = atoi(argv[2]);
    double limit = atof(argv[3]);
    P = malloc(sizeof(perm) * (size_t)MAX); col = malloc((size_t)N * MAX); bits = malloc(1 << 21);
    for (int s = 0; s < 4; s++) for (int t = 0; t < N; t++) S[s][t] = act("abcd"[s], t);
    perm q; for (int t = 0; t < N; t++) q[t] = t;
    find(q, 1); start[0] = 0; start[1] = 1;
    for (int r = 1; r <= to; r++) {
        for (int i = start[r - 1]; i < start[r]; i++) for (int s = 0; s < 4; s++) { for (int t = 0; t < N; t++) q[t] = S[s][P[i][t]]; find(q, 1); }
        start[r + 1] = n;
    }
    for (int i = 0; i < n; i++) for (int t = 0; t < N; t++) col[t][i] = P[i][t];
    for (int r = from; r <= to; r++) {
        int m = start[r + 1], left = m, rounds = 0;
        double t0 = cpu();
        for (int i = 0; i < m; i++) { alive[i] = 1; okf[i] = -1; ptr[i] = 0; }
        while (left) {
            rounds++;
            memset(bits, 0, 1 << 21);
            for (int i = 0; i < m; i++) if (alive[i]) { uint32_t k = key(P[i]); bits[k >> 5] |= 1u << (k & 31); }
            static int bad[MAX]; int nb = 0;
            for (int g = 0; g < m; g++) {
                if (!alive[g]) continue;
                if (okf[g] >= 0) { int *c = okc[g]; if (alive[okf[g]] && alive[c[0]] && alive[c[1]] && alive[c[2]] && alive[c[3]]) continue; ptr[g]++; }
                perm c[4], gi; const uint8_t *k[4][3];
                for (int t = 0; t < N; t++) gi[P[g][t]] = t;
                for (int s = 0; s < 4; s++) { for (int t = 0; t < N; t++) c[s][t] = gi[S[s][P[g][t]]]; for (int j = 0; j < 3; j++) k[s][j] = col[c[s][X[j]]]; }
                int f = ptr[g], good = 0;
                for (; f < m; f++) {
                    int s = 0;
                    for (; s < 4; s++) { uint32_t w = k[s][0][f] | k[s][1][f] << 8 | (uint32_t)k[s][2][f] << 16; if (!(bits[w >> 5] >> (w & 31) & 1)) break; }
                    if (s < 4 || !alive[f]) continue;
                    for (s = 0; s < 4; s++) { for (int t = 0; t < N; t++) q[t] = P[f][c[s][t]]; int i = find(q, 0); if (i < 0 || i >= m || !alive[i]) break; okc[g][s] = i; }
                    if (s == 4) { good = 1; break; }
                }
                ptr[g] = f; okf[g] = good ? f : -1;
                if (!good) bad[nb++] = g;
                if (cpu() > limit) { printf("radius %d: %d elements, not finished (round %d)\n", r, m, rounds); return 0; }
            }
            if (!nb) break;
            for (int i = 0; i < nb; i++) alive[bad[i]] = 0;
            left -= nb;
        }
        int inner = 0; while (inner <= r) { int all = 1; for (int i = start[inner]; i < start[inner + 1]; i++) all &= alive[i]; if (!all) break; inner++; }
        printf("radius %d: ball %d, largest shelter %d, contains the ball of radius %d, %d rounds, %.1f s\n", r, m, left, inner - 1, rounds, cpu() - t0);
        fflush(stdout);
    }
}
