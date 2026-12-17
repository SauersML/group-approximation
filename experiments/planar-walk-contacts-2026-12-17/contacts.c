/* Least number of contacts with the trace of a planar random walk.
 *
 * A walk of n = 4^k steps on Z^2; the trace is the union of the edges it used.
 * A curve moves through the unit squares. Crossing an unused edge is free,
 * crossing a used edge or passing through a visited vertex is one contact.
 * dist(f) = least number of contacts from the outside to the square f.
 * For 64 times t of the walk and s = 1..8 let C_s = min of dist over the
 * squares within distance 2^(k-s) of X_t, and C_loc = min over the 4 squares
 * at X_t. If finitely many contacts suffice in the scaling limit, C_s is tight
 * in k for each s; otherwise it grows with k.
 *
 * usage: contacts k seconds seed
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define T 64
#define S 8
#define CAP 200
static uint64_t st;
static uint64_t rnd(void) { /* splitmix64 */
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

int main(int argc, char **argv) {
    int k = atoi(argv[1]);
    double limit = atof(argv[2]);
    uint64_t seed = strtoull(argv[3], 0, 10);
    long n = 1L << (2 * k);
    double sum[S + 1] = {0}, sq[S + 1] = {0}, smax = 0;
    long hist[S + 1][CAP] = {{0}};
    long walks = 0;
    list cur = {0}, nxt = {0};
    clock_t t0 = clock();
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < limit) {
        uint64_t s0 = seed * 1000003ULL + walks * 0x5851f42d4c957f2dULL + k;
        long x = 0, y = 0, x0 = 0, x1 = 0, y0 = 0, y1 = 0;
        uint64_t b = 0;
        st = s0;
        for (long t = 0; t < n; t++) {
            if (!(t & 31)) b = rnd();
            int d = b & 3; b >>= 2;
            x += (d == 0) - (d == 1); y += (d == 2) - (d == 3);
            if (x < x0) x0 = x; if (x > x1) x1 = x;
            if (y < y0) y0 = y; if (y > y1) y1 = y;
        }
        long W = x1 - x0 + 5, H = y1 - y0 + 5, N = W * H;
        uint8_t *e = calloc(N, 1);          /* bit 0: edge to the right, bit 1: edge up, bit 2: visited */
        uint16_t *q = malloc(N * sizeof *q);
        if (!e || !q || N > 4000000000L) { puts("too large"); return 1; }
        long px[T], py[T];
        x = 2 - x0; y = 2 - y0; st = s0;
        e[y * W + x] |= 4;
        for (long t = 0, j = 0; t < n; t++) {
            if (j < T && t == (2 * j + 1) * n / (2 * T)) { px[j] = x; py[j] = y; j++; }
            if (!(t & 31)) b = rnd();
            int d = b & 3; b >>= 2;
            if (d == 0) { e[y * W + x] |= 1; x++; }
            else if (d == 1) { x--; e[y * W + x] |= 1; }
            else if (d == 2) { e[y * W + x] |= 2; y++; }
            else { y--; e[y * W + x] |= 2; }
            e[y * W + x] |= 4;
        }
        memset(q, 0xff, N * sizeof *q);
        /* square (i,j) has lower left vertex (i,j); 0 <= i < W-1, 0 <= j < H-1 */
        cur.n = nxt.n = 0;
        q[0] = 0; push(&cur, 0);
        int lev = 0, top = 0;
        while (cur.n) {
            while (cur.n) {
                uint32_t f = cur.a[--cur.n];
                if (q[f] != lev) continue;
                top = lev;
                long i = f % W, j = f / W;
                for (int dj = -1; dj <= 1; dj++) for (int di = -1; di <= 1; di++) {
                    if (!di && !dj) continue;
                    long a = i + di, c = j + dj;
                    if (a < 0 || c < 0 || a >= W - 1 || c >= H - 1) continue;
                    long g = c * W + a;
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
            lev++;
        }
        smax += top;
        double m[S + 1] = {0};
        for (int j = 0; j < T; j++) for (int s = 0; s <= S; s++) {
            long r = s ? (k >= s ? 1L << (k - s) : 0) : 0;
            int best = 65535;
            if (!r) {
                for (int u = 0; u < 4; u++) {
                    int v = q[(py[j] - (u >> 1)) * W + px[j] - (u & 1)];
                    if (v < best) best = v;
                }
            } else for (long c = py[j] - r; c < py[j] + r; c++) {
                if (c < 0 || c >= H - 1) continue;
                for (long a = px[j] - r; a < px[j] + r; a++) {
                    if (a < 0 || a >= W - 1) continue;
                    double dx = a + .5 - px[j], dy = c + .5 - py[j];
                    if (dx * dx + dy * dy <= (double)r * r && q[c * W + a] < best) best = q[c * W + a];
                }
            }
            m[s] += (double)best / T;
            hist[s][best < CAP ? best : CAP - 1]++;
        }
        for (int s = 0; s <= S; s++) { sum[s] += m[s]; sq[s] += m[s] * m[s]; }
        walks++;
        free(e); free(q);
    }
    /* one line per s: k s walks mean error q50 q90 q99 (s = 0: at the point itself), then the mean maximum */
    for (int s = 0; s <= S; s++) {
        double mean = sum[s] / walks, var = sq[s] / walks - mean * mean;
        long tot = walks * T, acc = 0; int qu[3] = {-1, -1, -1};
        double lv[3] = {.5, .9, .99};
        for (int v = 0; v < CAP; v++) {
            acc += hist[s][v];
            for (int z = 0; z < 3; z++) if (qu[z] < 0 && acc >= lv[z] * tot) qu[z] = v;
        }
        printf("R %d %d %ld %.4f %.4f %d %d %d\n", k, s, walks, mean, walks > 1 ? __builtin_sqrt(var / (walks - 1)) : 0., qu[0], qu[1], qu[2]);
    }
    printf("M %d %ld %.3f\n", k, walks, smax / walks);
    return 0;
}
