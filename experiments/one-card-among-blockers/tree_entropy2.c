/* Spreading of one particle among blockers on the 3-regular tree, from both sides.
 *
 * Same process as tree_entropy.c: every link rings at rate 1/3; a ring exchanges a
 * blocker with the content of a free place; given the paths of the blockers the law q
 * of one tagged particle flows on links between two free places at rate 1/3.
 * Every place except the root is blocked with probability 1-u at the start.
 *
 * New: at time s a place z is drawn from q, and a second law p starts at z.
 * Output, one line per sample and time t = s + every, s + 2 every, ...:
 *   u  sample  t  s  H  D  D12  D10  D8  D6  D4  top10  top6  leaf
 * H   = -sum q log q
 * D   = sum p log(p/q);            mean D(t)/s >= h(u) for every t
 * D_R = the same with all places below level R lumped into their ancestor at level R;
 *       limit in t of mean D_R(t)/s <= h(u)
 * top_m = mass of p above level m (judges the error of D_R at finite t, R <= m-2)
 * leaf  = mass of q on the last two levels (matters for H and D, hardly for D_R)
 *
 * Test: u = 1 gives h = log(2)/3 = 0.23105.
 * Build:  cc -O3 -march=native -o tree_entropy2 tree_entropy2.c -lm
 * Run:    ./tree_entropy2 u depth s tmax every samples seed [dt]
 * Memory: about 41 bytes per place, 3*(2^depth - 1) + 1 places (depth 20: 130 MB)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t st[4];

static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static uint64_t next64(void) {
    uint64_t r = rotl(st[0] + st[3], 23) + st[0], t = st[1] << 17;
    st[2] ^= st[0];
    st[3] ^= st[1];
    st[1] ^= st[2];
    st[0] ^= st[3];
    st[2] ^= t;
    st[3] = rotl(st[3], 45);
    return r;
}

static void seed_rng(uint64_t x) {
    for (int i = 0; i < 4; i++) {
        x += 0x9e3779b97f4a7c15ULL;
        uint64_t z = x;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        st[i] = z ^ (z >> 31);
    }
}

static double unif(void) { return ((next64() >> 11) + 1) * 0x1.0p-53; }

static inline int64_t parent(int64_t i) { return i <= 3 ? 0 : (i - 2) / 2; }

static int64_t count(int l) { return 1 + 3 * (((int64_t)1 << l) - 1); }

static double *q, *p, *dq, *gq, *gp;
static uint8_t *b;

static void diffuse(double *a, int64_t n, double h) {
    double r = h / 3.0;
    memset(dq, 0, (size_t)n * sizeof *dq);
    for (int64_t i = 1; i < n; i++) {
        int64_t j = parent(i);
        double f = (b[i] | b[j]) ? 0.0 : r * (a[j] - a[i]);
        dq[i] += f;
        dq[j] -= f;
    }
    for (int64_t i = 0; i < n; i++) a[i] += dq[i];
}

static double divergence(const double *a, const double *c, int64_t n) {
    double d = 0;
    for (int64_t i = 0; i < n; i++)
        if (a[i] > 0 && c[i] > 0) d += a[i] * log(a[i] / c[i]);
    return d;
}

static double mass_above(const double *a, int level) {
    double m = 0;
    for (int64_t i = 0; i < count(level - 1); i++) m += a[i];
    return m;
}

int main(int argc, char **argv) {
    if (argc < 8) {
        fprintf(stderr, "use: %s u depth s tmax every samples seed [dt]\n", argv[0]);
        return 2;
    }
    double u = atof(argv[1]);
    int depth = atoi(argv[2]), s = atoi(argv[3]), tmax = atoi(argv[4]);
    int every = atoi(argv[5]), samples = atoi(argv[6]);
    uint64_t seed = strtoull(argv[7], NULL, 10);
    double dt = argc > 8 ? atof(argv[8]) : 0.05;
    if (!(u > 0 && u <= 1) || depth < 13 || depth > 24 || s < 1 || tmax <= s ||
        every < 1 || samples < 1 || !(dt > 0 && dt <= 0.2)) {
        fprintf(stderr, "bad parameters (depth 13 to 24)\n");
        return 2;
    }
    int steps = (int)lround(1.0 / dt);
    dt = 1.0 / steps;
    int64_t n = count(depth), links = n - 1;
    size_t bytes = (size_t)n * sizeof(double);
    q = malloc(bytes);
    p = malloc(bytes);
    dq = malloc(bytes);
    gq = malloc(bytes);
    gp = malloc(bytes);
    b = malloc((size_t)n);
    if (!q || !p || !dq || !gq || !gp || !b) {
        fprintf(stderr, "no memory\n");
        return 1;
    }
    double rate = links / 3.0;
    for (int k = 0; k < samples; k++) {
        seed_rng(seed * 1000003ULL + (uint64_t)k);
        for (int64_t i = 0; i < n; i++) b[i] = unif() > u;
        b[0] = 0;
        memset(q, 0, bytes);
        memset(p, 0, bytes);
        q[0] = 1.0;
        int act = 3, second = 0;
        double next = -log(unif()) / rate, now = 0.0;
        for (int t = 1; t <= tmax; t++) {
            for (int j = 0; j < steps; j++) {
                while (act < depth) {
                    double m = 0;
                    for (int64_t i = count(act - 2); i < count(act); i++) m += q[i];
                    if (m == 0.0) break;
                    if (m < 1e-13 && act > 6) break;
                    act++;
                }
                int64_t na = count(act);
                diffuse(q, na, 0.5 * dt);
                if (second) diffuse(p, na, 0.5 * dt);
                double end = now + dt;
                while (next <= end) {
                    int64_t i = 1 + (int64_t)(unif() * links);
                    if (i > links) i = links;
                    int64_t o = parent(i);
                    if (b[i] != b[o]) {
                        uint8_t c = b[i];
                        b[i] = b[o];
                        b[o] = c;
                        double x = q[i];
                        q[i] = q[o];
                        q[o] = x;
                        x = p[i];
                        p[i] = p[o];
                        p[o] = x;
                    }
                    next += -log(unif()) / rate;
                }
                now = end;
                diffuse(q, na, 0.5 * dt);
                if (second) diffuse(p, na, 0.5 * dt);
            }
            if (t == s) {
                double x = unif(), sum = 0;
                int64_t z = -1;
                for (int64_t i = 0; i < n; i++) {
                    if (q[i] <= 0) continue;
                    z = i;
                    sum += q[i];
                    if (sum >= x) break;
                }
                p[z] = 1.0;
                second = 1;
            }
            if (t <= s || (t - s) % every) continue;
            double h = 0, mq = 0, mp = 0, leaf = 0;
            for (int64_t i = 0; i < n; i++) {
                if (q[i] > 0) h -= q[i] * log(q[i]);
                mq += q[i];
                mp += p[i];
                if (i >= count(depth - 2)) leaf += q[i];
            }
            if (fabs(mq - 1) > 1e-6 || fabs(mp - 1) > 1e-6) {
                fprintf(stderr, "mass %g %g at t = %d\n", mq, mp, t);
                return 1;
            }
            printf("%g %d %d %d %.8g %.8g", u, k, t, s, h, divergence(p, q, n));
            memcpy(gq, q, bytes);
            memcpy(gp, p, bytes);
            int64_t top = n;
            for (int R = 12; R >= 4; R -= 2) {
                for (int64_t i = top - 1; i >= count(R); i--) {
                    gq[parent(i)] += gq[i];
                    gp[parent(i)] += gp[i];
                }
                top = count(R);
                printf(" %.8g", divergence(gp, gq, top));
            }
            printf(" %.3g %.3g %.3g\n", mass_above(p, 10), mass_above(p, 6), leaf);
        }
        fflush(stdout);
    }
    return 0;
}
