/* Pure mathematics: scale-to-scale map for sealing probabilities, with the true
 * dependence between boxes. Made-up random data only. Units and strands as in front.c:
 * annulus A = [-3,3]^2 minus (-1,1)^2, disc of radius 10 = R steps, unit u = R/10.
 *
 * Boxes at three sizes: half side s = 1/m for m = 5, 10, 20, centres on a grid, with
 * [-3s,3s]^2 + centre inside A. For each box: N_j = strands it sees (pieces in D(10s)
 * that hit D(5s)) and V_j = least number of contacts of a closed curve in its own annulus.
 * If the squares of boxes with a finite closed curve cover a circuit around the hole, then
 * the outer boundary of the union of the insides is such a curve in A.
 *
 * A strand is a walk from a uniform point of |z| = 5 to the exit from D(0,10): the part of
 * a piece in D(0,10) before it hits D(0,5) meets no annulus and hits no disc D(5s).
 * With charge > 0 the set also contains a random-walk loop soup in D(0,10) (Wilson's
 * algorithm, thinned by Polya urns; charge = 2 alpha). A loop that leaves the disc D(10s)
 * of a box and hits its D(5s) counts there like strands do; the loops inside D(10s) are a
 * fresh soup. So q depends on N alone, but now q(0) > 0.
 *
 * cop flow R N samples vmax seed CHARGE       how often V = 0, 1, ..., vmax, V > vmax in A
 * cop sample R N samples seed CHARGE OUT      N_j and V_j for all boxes
 * cop iterate seed vlist cutlist SMALLFLOW BIGFLOW OUT...    q -> F(q) -> ...
 *
 * iterate: U_j = rank of V_j among all boxes of the same size with the same N_j (ties at
 * random), so U_j is uniform and small for large V_j. Box j is bad if U_j < q(N_j).
 * Start "raw": q(N) = P(V > v) on the big grid. It may be too small, since a finite grid
 * underestimates V. Start "safe": t + 2 max(0, t - t') + 2 standard errors, where t, t' are
 * the values on the big and the small grid; it is 1 if t - t' > .05; and every later value
 * is an upper confidence bound. "free": as raw, but with independent ranks (too good).
 * For N > cut always q = 1. The result means something only if it follows the cut-off.
 * Control 1: v = 0 (no contact allowed) has the true value P(V > 0) > 0.
 * Control 2: charge 1, where the answer "no" is expected.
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

#define SIZES 3
static const int M[SIZES] = {5, 10, 20}, DEN[SIZES] = {2, 2, 1};   /* centre = 2 i /(m den) */
#define FINE 20                          /* raster cells of side 1/FINE */
#define VCAP 60
#define NCAP 40
static int nbox; static struct box { int z, i, j; } *B;             /* centre = (i,j) 2/(m den) */
static int *at[SIZES], half[SIZES];
static void boxes(void) {
    for (int pass = 0; pass < 2; pass++) {
        nbox = 0;
        for (int z = 0; z < SIZES; z++) {
            int k = M[z] * DEN[z]; half[z] = 2 * k;
            if (!pass) { at[z] = need((size_t)(4 * k + 1) * (4 * k + 1) * sizeof(int)); }
            for (int i = -2 * k; i <= 2 * k; i++) for (int j = -2 * k; j <= 2 * k; j++) {
                int c = 2 * norm(i, j), id = (i + 2 * k) * (4 * k + 1) + j + 2 * k; /* |centre| = c/k */
                int ok = c >= k + 3 * DEN[z] && c <= 3 * k - 3 * DEN[z];
                if (!pass) at[z][id] = -1;
                if (!ok) continue;
                if (pass) { B[nbox] = (struct box){z, i, j}; at[z][id] = nbox; }
                nbox++;
            }
        }
        if (!pass) B = need(nbox * sizeof *B);
    }
}

/* ---------- sample ---------- */
static uint8_t *mark, *used, *from; static int *stack; static int wide, off, vcap = VCAP;

static int contacts(int cx, int cy, int s) {     /* centre and half side in lattice steps */
    const int o = 3 * s, w = 2 * o + 1, step[4] = {w, -w, 1, -1};
    const size_t area = (size_t)w * w;
    memset(used, 0, area);
    int V = 0;
    while (V <= vcap) {
        memset(from, 255, area);
        int top = 0, end = -1;
#define MK(v) mark[(size_t)((v) / w - o + cx + off) * wide + ((v) % w - o + cy + off)]
        for (int a = -s; a <= s; a++) for (int e = -1; e <= 1; e += 2) {
            int v1 = (a + o) * w + e * s + o, v2 = (e * s + o) * w + a + o;
            if (from[v1] == 255 && MK(v1)) { from[v1] = 4; stack[top++] = v1; }
            if (from[v2] == 255 && MK(v2)) { from[v2] = 4; stack[top++] = v2; }
        }
        while (top && end < 0) {
            int v = stack[--top], x = v / w - o, y = v % w - o;
            int mk = mark[(size_t)(x + cx + off) * wide + (y + cy + off)] & ~used[v];
            for (int d = 0; d < 4; d++) {
                if (!(mk >> d & 1)) continue;
                int n = norm(x + DX[d], y + DY[d]);
                if (n < s) continue;
                int z = v + step[d];
                if (from[z] != 255) continue;
                from[z] = d;
                if (n == o) { end = z; break; }
                stack[top++] = z;
            }
        }
        if (end < 0) break;
        for (int z = end; from[z] != 4;) {
            int d = from[z], v = z - step[d];
            if (used[z] >> (d ^ 1) & 1) used[z] &= ~(1 << (d ^ 1)); else used[v] |= 1 << d;
            z = v;
        }
        V++;
    }
    return V;
}

static int R, u, gap, cx[SIZES], na, lx, ly, counting; static uint8_t *cnt, *on; static int *act;
static void begin(void) { for (int a = 0; a < na; a++) on[act[a]] = 0; na = 0; lx = 1 << 20; ly = 0; counting = 1; }
static inline void visit(int x, int y) {
    if (iabs(x - lx) + iabs(y - ly) < gap) return;
    lx = x; ly = y;
    for (int a = 0; a < na;) {
        struct box b = B[act[a]];
        long s = u / M[b.z], ex = (long)b.i * cx[b.z] - x, ey = (long)b.j * cx[b.z] - y;
        if (ex * ex + ey * ey >= 100 * s * s) { on[act[a]] = 0; act[a] = act[--na]; } else a++;
    }
    if (norm(x, y) > 4 * u) return;                          /* no disc D(5s) reaches so far */
    for (int z = 0; z < SIZES; z++) {
        const int s = u / M[z], g = cx[z], h = half[z];
        int i0 = (int)ceil((x - 5.0 * s) / g), i1 = (int)floor((x + 5.0 * s) / g);
        int j0 = (int)ceil((y - 5.0 * s) / g), j1 = (int)floor((y + 5.0 * s) / g);
        if (i0 < -h) i0 = -h;
        if (i1 > h) i1 = h;
        if (j0 < -h) j0 = -h;
        if (j1 > h) j1 = h;
        for (int i = i0; i <= i1; i++) for (int j = j0; j <= j1; j++) {
            int id = at[z][(i + h) * (2 * h + 1) + j + h];
            if (id < 0 || on[id]) continue;
            long ex = (long)i * g - x, ey = (long)j * g - y;
            if (ex * ex + ey * ey < 25L * s * s) { on[id] = 1; act[na++] = id; if (counting && cnt[id] < 255) cnt[id]++; }
        }
    }
}
static inline void edge(int x, int y, int d) {
    int a = x + DX[d], b = y + DY[d];
    if (norm(x, y) > off || norm(a, b) > off) return;
    mark[(size_t)(x + off) * wide + (y + off)] |= 1 << d;
    mark[(size_t)(a + off) * wide + (b + off)] |= 1 << (d ^ 1);
}
static void strand(int track) {
    double t = 2 * acos(-1.0) * uni();
    int x = (int)lround(R / 2.0 * cos(t)), y = (int)lround(R / 2.0 * sin(t)), left = 0; uint64_t bits = 0;
    if (track) begin();
    while ((long)x * x + (long)y * y < (long)R * R) {
        if (track) visit(x, y);
        if (!left) { bits = next(); left = 32; }
        int d = bits & 3; bits >>= 2; left--;
        edge(x, y, d); x += DX[d]; y += DY[d];
    }
}
static void soup(double al, int track) {
    static uint8_t *tree; static uint32_t *last; static struct pt { short x, y; } *P; static size_t cap = 1 << 22;
    const int w = 2 * R + 1; const size_t area = (size_t)w * w;
    if (!tree) { tree = need(area); last = need(area * 4); P = need(cap * sizeof *P); }
    memset(tree, 0, area);
#define AT(p) ((size_t)((p).x + R) * w + (p).y + R)
    for (int x0 = -R + 1; x0 < R; x0++) for (int y0 = -R + 1; y0 < R; y0++) {
        if ((long)x0 * x0 + (long)y0 * y0 >= (long)R * R || tree[(size_t)(x0 + R) * w + y0 + R]) continue;
        size_t m = 0; struct pt v = {(short)x0, (short)y0}; int left = 0; uint64_t bits = 0;
        P[0] = v; last[AT(v)] = 0;
        while (!tree[AT(v)] && (long)v.x * v.x + (long)v.y * v.y < (long)R * R) {
            if (!left) { bits = next(); left = 32; }
            int d = bits & 3; bits >>= 2; left--;
            v.x += DX[d]; v.y += DY[d];
            if (++m == cap) { cap *= 2; P = realloc(P, cap * sizeof *P); if (!P) exit(3); }
            P[m] = v; last[AT(v)] = (uint32_t)m;
        }
        for (size_t t = 0; t < m;) {                 /* P[t]: first visit after the earlier part */
            const struct pt c = P[t]; const size_t z = last[AT(c)];
            double kept = 0, all = 0;
            for (size_t b = t; b < z;) {              /* one excursion from c to c */
                size_t e = b + 1; int r = 0;
                while (P[e].x != c.x || P[e].y != c.y) { int n = norm(P[e].x - c.x, P[e].y - c.y); if (n > r) r = n; e++; }
                if (uni() * (1 + all) < al + kept) {
                    kept += 1;
                    for (size_t i = b; i < e; i++) {
                        int ax = P[i + 1].x - P[i].x, ay = P[i + 1].y - P[i].y;
                        edge(P[i].x, P[i].y, ax ? (ax > 0 ? 0 : 1) : (ay > 0 ? 2 : 3));
                    }
                    if (track && 2 * r >= 5 * (u / FINE)) {   /* twice around; only the second time counts */
                        begin(); counting = 0;
                        for (size_t i = b; i < e; i++) visit(P[i].x, P[i].y);
                        counting = 1;
                        for (size_t i = b; i < e; i++) visit(P[i].x, P[i].y);
                    }
                }
                all += 1; b = e;
            }
            tree[AT(c)] = 1; t = z + 1;
        }
    }
}
static int setup(const char *r, const char *seed_, int biggest) {     /* biggest: half side of the largest annulus */
    R = atoi(r); u = R / 10;
    uint64_t seed = strtoull(seed_, 0, 10);
    for (int i = 0; i < 4; i++) s4[i] = sm(&seed);
    if (R < 200 || R % 200 || R > 16000) { fprintf(stderr, "R must be a multiple of 200\n"); return 2; }
    off = 3 * u; wide = 2 * off + 1; gap = u / FINE / 4 < 1 ? 1 : u / FINE / 4;
    const int s = u / biggest; const size_t big = (size_t)(6 * s + 1) * (6 * s + 1);
    mark = need((size_t)wide * wide); used = need(big); from = need(big); stack = need(big * sizeof *stack);
    return 0;
}
static int flow(char **argv) {
    const int N = atoi(argv[3]), S = atoi(argv[4]); vcap = atoi(argv[5]);
    const double al = atof(argv[7]) / 2;
    if (setup(argv[2], argv[6], 1)) return 2;
    long *hist = need((vcap + 2) * sizeof *hist);
    for (int k = 0; k < S; k++) {
        memset(mark, 0, (size_t)wide * wide);
        for (int p = 0; p < N; p++) strand(0);
        if (al > 0) soup(al, 0);
        hist[contacts(0, 0, u)]++;
    }
    printf("flow R=%d N=%d samples=%d vmax=%d :", R, N, S, vcap);
    for (int v = 0; v <= vcap + 1; v++) printf(" %ld", hist[v]);
    printf("\n");
    return 0;
}
static int sample(char **argv) {
    const int N = atoi(argv[3]), S = atoi(argv[4]); const double al = atof(argv[6]) / 2;
    if (setup(argv[2], argv[5], M[0])) return 2;
    FILE *out = fopen(argv[7], "wb"); if (!out) return 5;
    boxes();
    cnt = need(nbox); on = need(nbox); act = need(nbox * sizeof *act); uint8_t *val = need(nbox);
    for (int z = 0; z < SIZES; z++) cx[z] = 2 * u / (M[z] * DEN[z]);
    int head[4] = {R, N, S, nbox}; fwrite(head, sizeof head, 1, out);
    for (int k = 0; k < S; k++) {
        memset(mark, 0, (size_t)wide * wide); memset(cnt, 0, nbox);
        for (int p = 0; p < N; p++) strand(1);
        if (al > 0) soup(al, 1);
        for (int b = 0; b < nbox; b++)
            val[b] = !cnt[b] && al <= 0 ? 0 : cnt[b] > NCAP ? VCAP + 1 : contacts(B[b].i * cx[B[b].z], B[b].j * cx[B[b].z], u / M[B[b].z]);
        fwrite(cnt, 1, nbox, out); fwrite(val, 1, nbox, out);
    }
    return fclose(out) ? 5 : 0;
}

/* ---------- iterate ---------- */
#define SIDE (6 * FINE)                  /* raster cells per side, covers [-3,3]^2 */
static uint8_t cover[SIDE][SIDE], seen[SIDE][SIDE];
static int blocked(void) {               /* uncovered cells 4-connected from hole to outside? */
    static int todo[SIDE * SIDE]; int top = 0;
    memset(seen, 0, sizeof seen);
    const int a0 = 2 * FINE - 1, a1 = 4 * FINE;       /* ring of cells just outside the hole */
    for (int i = a0; i <= a1; i++) for (int j = a0; j <= a1; j++) {
        if (i != a0 && i != a1 && j != a0 && j != a1) { seen[i][j] = 1; continue; }
        if (!cover[i][j]) { seen[i][j] = 1; todo[top++] = i * SIDE + j; }
    }
    while (top) {
        int v = todo[--top], i = v / SIDE, j = v % SIDE;
        if (!i || !j || i == SIDE - 1 || j == SIDE - 1) return 1;
        for (int d = 0; d < 4; d++) {
            int a = i + DX[d], b = j + DY[d];
            if (seen[a][b] || cover[a][b]) continue;
            seen[a][b] = 1; todo[top++] = a * SIDE + b;
        }
    }
    return 0;
}

static int iterate(int argc, char **argv) {
    uint64_t seed = strtoull(argv[2], 0, 10);
    for (int i = 0; i < 4; i++) s4[i] = sm(&seed);
    boxes();
    const int F = argc - 7;
    if (F < 1 || F > 64) return 2;
    int N[64], S[64]; uint8_t *cnt[64], *val[64];
    static double hist[SIZES][NCAP + 1][VCAP + 3];
    for (int f = 0; f < F; f++) {
        FILE *in = fopen(argv[7 + f], "rb"); int head[4];
        if (!in || fread(head, sizeof head, 1, in) != 1 || head[3] != nbox) { fprintf(stderr, "bad file %s\n", argv[7 + f]); return 5; }
        N[f] = head[1]; S[f] = head[2];
        if (f && N[f] <= N[f - 1]) { fprintf(stderr, "give the files with N increasing\n"); return 5; }
        cnt[f] = need((size_t)S[f] * nbox); val[f] = need((size_t)S[f] * nbox);
        for (int k = 0; k < S[f]; k++) {
            if (fread(cnt[f] + (size_t)k * nbox, 1, nbox, in) != (size_t)nbox) return 5;
            if (fread(val[f] + (size_t)k * nbox, 1, nbox, in) != (size_t)nbox) return 5;
            for (int b = 0; b < nbox; b++) {
                int c = cnt[f][(size_t)k * nbox + b];
                if (c <= NCAP) hist[B[b].z][c][val[f][(size_t)k * nbox + b]] += 1;
            }
        }
        fclose(in);
    }
    printf("boxes %d, files %d\nP(V_j > v) in small boxes against their count, for v = 0 4 16\n", nbox, F);
    for (int z = 0; z < SIZES; z++) for (int c = 0; c <= 12; c++) {
        double t = 0, a = 0, b = 0, e = 0;
        for (int v = 0; v < VCAP + 3; v++) { double h = hist[z][c][v]; t += h; if (v > 0) a += h; if (v > 4) b += h; if (v > 16) e += h; }
        if (t > 0) printf("m=%2d count %2d boxes %9.0f : %.3f %.3f %.3f\n", M[z], c, t, a / t, b / t, e / t);
    }
    for (int z = 0; z < SIZES; z++) for (int c = 0; c <= NCAP; c++) {   /* above[v] = P(V > v) */
        double t = 0, up = 0; for (int v = 0; v < VCAP + 3; v++) t += hist[z][c][v];
        if (t <= 0) continue;
        for (int v = VCAP + 2; v >= 0; v--) { double h = hist[z][c][v] / t; hist[z][c][v] = up; up += h; }
    }
    static double tail[2][NCAP + 1][1024]; static long size[NCAP + 1]; int vtop = 1023;
    for (int g = 0; g < 2; g++) {                                      /* small grid, big grid */
        FILE *in = fopen(argv[5 + g], "r"); if (!in) return 5;
        for (int n = 0; n <= NCAP; n++) tail[g][n][0] = -1;
        for (int r, n, sa, vm; fscanf(in, " flow R=%d N=%d samples=%d vmax=%d :", &r, &n, &sa, &vm) == 4;) {
            static long h[1026]; double sum = 0;
            if (vm > 1022) return 6;
            for (int v = 0; v <= vm + 1; v++) if (fscanf(in, "%ld", &h[v]) != 1) return 6;
            if (n <= NCAP) { size[n] = sa; for (int v = vm; v >= 0; v--) { sum += h[v + 1]; tail[g][n][v] = sum / sa; } }
            if (vm < vtop) vtop = vm;
        }
        fclose(in);
    }
    int cuts[8], nc = 0; for (char *t = strtok(argv[4], ","); t && nc < 8; t = strtok(0, ",")) cuts[nc++] = atoi(t);
    static const char *const NAME[3] = {"raw", "safe", "free"};
    for (char *t = strtok(argv[3], ","); t; t = strtok(0, ",")) for (int kind = 0; kind < 3; kind++) for (int cc = 0; cc < nc; cc++) {
        const int v0 = atoi(t), cut = cuts[cc]; double q[256], known[NCAP + 1];
        if (v0 > vtop || (kind == 2 && cc)) continue;
        for (int n = 0; n <= NCAP; n++) {
            known[n] = -1;
            if (tail[1][n][0] < 0) continue;
            double b = tail[1][n][v0], d = tail[0][n][0] < 0 ? 1 : b - tail[0][n][v0];
            known[n] = kind != 1 ? b : d > .05 ? 1 : b + 2 * (d > 0 ? d : 0) + 2 * sqrt(b * (1 - b) / size[n]) + 1.0 / size[n];
            if (known[n] > 1) known[n] = 1;
        }
        if (known[0] < 0) known[0] = 0;
        for (int n = 0; n < 256; n++) {
            q[n] = 1;
            if (n > cut || n > NCAP) continue;
            int lo = n, hi = n;
            while (known[lo] < 0) lo--;
            while (hi <= NCAP && known[hi] < 0) hi++;
            if (hi <= NCAP) q[n] = hi == lo ? known[hi] : known[lo] + (known[hi] - known[lo]) * (n - lo) / (hi - lo);
        }
        printf("\nstart v=%d, %s, cut %d\n   N ", v0, NAME[kind], cut);
        for (int f = 0; f < F; f++) printf(" %5d", N[f]);
        printf("\n   0 "); for (int f = 0; f < F; f++) printf(" %.3f", q[N[f]]);
        printf("\n");
        for (int it = 1; it <= 30; it++) {
            double g[64];
            for (int f = 0; f < F; f++) {
                int bl = 0;
                if (N[f] > cut) { g[f] = 1; continue; }
                for (int k = 0; k < S[f]; k++) {
                    const uint8_t *c = cnt[f] + (size_t)k * nbox, *w = val[f] + (size_t)k * nbox;
                    memset(cover, 0, sizeof cover);
                    for (int b = 0; b < nbox; b++) {
                        double p = c[b] > NCAP ? 1 : q[c[b]], r;
                        if (p >= 1) continue;
                        if (p > 0) {
                            if (kind == 2) r = uni();
                            else { const double *a = hist[B[b].z][c[b]]; int v = w[b]; r = a[v] + uni() * ((v ? a[v - 1] : 1) - a[v]); }
                            if (r < p) continue;
                        }
                        const int m = M[B[b].z], h = FINE / m, i = B[b].i * 2 * h / DEN[B[b].z] + 3 * FINE, j = B[b].j * 2 * h / DEN[B[b].z] + 3 * FINE;
                        for (int a = i - h; a < i + h; a++) memset(&cover[a][j - h], 1, 2 * h);
                    }
                    bl += blocked();
                }
                g[f] = (bl + 1.0 + (kind == 1 ? 1.5 * sqrt(bl + 1.0) : 0)) / (S[f] + 1.0);     /* never exactly 0 */
                if (g[f] > 1) g[f] = 1;
            }
            const double g0 = N[0] == 0 ? g[0] : 0;
            for (int n = 0; n < 256; n++) {
                int f = 0; while (f < F && N[f] < n) f++;
                if (n > cut || f == F) { q[n] = 1; continue; }
                if (n == 0) { q[0] = g0; continue; }
                double a = f ? g[f - 1] : 0; int m = f ? N[f - 1] : 0;
                q[n] = a + (g[f] - a) * (n - m) / (N[f] - m);
            }
            if (it <= 5 || it % 10 == 0) { printf("%4d ", it); for (int f = 0; f < F; f++) printf(" %.3f", g[f]); printf("\n"); }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 8 && !strcmp(argv[1], "flow")) return flow(argv);
    if (argc == 8 && !strcmp(argv[1], "sample")) return sample(argv);
    if (argc >= 8 && !strcmp(argv[1], "iterate")) return iterate(argc, argv);
    fprintf(stderr, "see the head of cop.c\n"); return 2;
}
