/* As crossing.c: N independent random walk excursions from the left to the right
 * side of a 3L x L rectangle, V = least number of contacts of a curve from the
 * bottom to the top. New: V is measured in two windows, the middle square
 * [L,2L] x [0,L] and its middle half [5L/4,7L/4] x [0,L]; and the passes of all
 * paths over the middle square are counted.
 *
 * usage: crossing2 N k seconds seed      (L = 2^k, k >= 2)
 * output: F N k samples passes v:count ...   (middle square, one line per number of passes)
 *         G N k samples v:count ...          (middle half)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CAP 20000
#define PASS 64
static uint64_t st;
static inline uint64_t rnd(void) {
    uint64_t z = (st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
typedef struct { uint32_t *a; size_t n, cap; } list;
static void push(list *l, uint32_t x) {
    if (l->n == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 1 << 16;
        l->a = realloc(l->a, l->cap * sizeof *l->a);
        if (!l->a) { puts("out of memory"); exit(1); }
    }
    l->a[l->n++] = x;
}

static long L, W, H;
static uint8_t *e;
static uint16_t *q;
static list cur, nxt;

/* least number of contacts from the bottom to the top over the columns x0 <= x < x1 */
static int least(long x0, long x1) {
    for (long j = 0; j < L; j++) memset(q + j * W + x0, 0xff, (x1 - x0) * sizeof *q);
    cur.n = nxt.n = 0;
    for (long i = x0; i < x1; i++) { q[i] = 0; push(&cur, i); }
    for (int lev = 0; cur.n; lev++) {
        while (cur.n) {
            uint32_t f = cur.a[--cur.n];
            if (q[f] != lev) continue;
            long i = f % W, j = f / W;
            if (j == L - 1) return lev;
            for (int dj = -1; dj <= 1; dj++) for (int di = -1; di <= 1; di++) {
                if (!di && !dj) continue;
                long A = i + di, B = j + dj;
                if (A < x0 || B < 0 || A >= x1 || B >= L) continue;
                long g = B * W + A;
                if (q[g] <= lev) continue;
                int cost;
                if (di && dj) {
                    if (!(e[(j + (dj > 0)) * W + i + (di > 0)] & 4)) continue;
                    cost = 1;
                } else if (di) cost = (e[j * W + i + (di > 0)] >> 1) & 1;
                else cost = e[(j + (dj > 0)) * W + i] & 1;
                if (q[g] > lev + cost) {
                    q[g] = lev + cost;
                    push(cost ? &nxt : &cur, (uint32_t)g);
                }
            }
        }
        list h = cur; cur = nxt; nxt = h; nxt.n = 0;
    }
    return CAP - 1;
}

int main(int argc, char **argv) {
    if (argc < 5) return 2;
    int np = atoi(argv[1]), k = atoi(argv[2]);
    double limit = atof(argv[3]);
    L = 1L << k; W = 3 * L + 1; H = L + 1;
    st = strtoull(argv[4], 0, 10) * 0x5851f42d4c957f2dULL + k * 1000003ULL + np;
    double c = cos(M_PI / L), a = acosh(2 - c);
    double *R = calloc(W, sizeof *R), *U = calloc(H, sizeof *U), *D = calloc(H, sizeof *D);
    for (long x = 1; x < W - 1; x++) R[x] = sinh(a * (x + 1)) / (4 * sinh(a * x));
    for (long y = 1; y < H - 1; y++) {
        U[y] = y == H - 2 ? 0 : sin(M_PI * (y + 1) / L) / (4 * sin(M_PI * y / L));
        D[y] = y == 1 ? 0 : sin(M_PI * (y - 1) / L) / (4 * sin(M_PI * y / L));
    }
    e = malloc(W * H);
    q = malloc(W * H * sizeof *q);
    long (*full)[CAP] = calloc(PASS, sizeof *full), *half = calloc(CAP, sizeof *half), samples = 0;
    clock_t t0 = clock();
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < limit) {
        memset(e, 0, W * H);
        int passes = 0;
        for (int p = 0; p < np; p++) {
            long x = 1, y;
            int right = 0;
            do y = lround(L / M_PI * acos(1 - 2 * ((rnd() >> 11) * 0x1p-53))); while (y < 1 || y > L - 1);
            e[y * W + x] |= 4;
            while (x < 3 * L) {
                double r = (rnd() >> 11) * 0x1p-53;
                if ((r -= R[x]) < 0) { e[y * W + x] |= 1; x++; }
                else if ((r -= U[y]) < 0) { e[y * W + x] |= 2; y++; }
                else if ((r -= D[y]) < 0) { y--; e[y * W + x] |= 2; }
                else if (x > 1) { x--; e[y * W + x] |= 1; }
                else continue;
                e[y * W + x] |= 4;
                if (right ? x == L : x == 2 * L) { right = !right; passes++; }
            }
        }
        int v = least(L, 2 * L), h = least(L + L / 4, 2 * L - L / 4);
        full[passes < PASS ? passes : PASS - 1][v < CAP ? v : CAP - 1]++;
        half[h < CAP ? h : CAP - 1]++;
        samples++;
    }
    for (int p = 0; p < PASS; p++) {
        int any = 0;
        for (int v = 0; v < CAP; v++) if (full[p][v]) {
            if (!any++) printf("F %d %d %ld %d", np, k, samples, p);
            printf(" %d:%ld", v, full[p][v]);
        }
        if (any) puts("");
    }
    printf("G %d %d %ld", np, k, samples);
    for (int v = 0; v < CAP; v++) if (half[v]) printf(" %d:%ld", v, half[v]);
    puts("");
    return 0;
}
