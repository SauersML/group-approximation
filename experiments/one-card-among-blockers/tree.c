/* Spreading of one particle among blockers on the 3-regular tree.
 *
 * Every link rings at rate 1/3. A ring exchanges a blocker with the content of
 * a free place. Given all paths of the blockers, the law q of one tagged
 * particle moves by diffusion on links between two free places (rate 1/3 per
 * link) and is carried along by the blockers. Blockers start in equilibrium:
 * every place except the root is blocked with probability 1-u, independently.
 *
 * Output, one line per sample and whole time t:
 *   u  sample  t  H  S2  leaf
 * H = -sum q log q, S2 = sum q^2, leaf = mass on the last two levels.
 *
 * Tests: for u = 1 the slope of H tends to log(2)/3 = 0.23105.
 *
 * Build:  cc -O3 -march=native -o tree tree.c -lm
 * Run:    ./tree u depth tmax samples seed [dt]
 * Memory: about 20 bytes per place, 3*(2^depth - 1) + 1 places
 *         (depth 20: 63 MB, depth 22: 252 MB).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t s[4];

static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static uint64_t next64(void) {
    uint64_t r = rotl(s[0] + s[3], 23) + s[0], t = s[1] << 17;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 45);
    return r;
}

static void seed_rng(uint64_t x) {
    for (int i = 0; i < 4; i++) {
        x += 0x9e3779b97f4a7c15ULL;
        uint64_t z = x;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        s[i] = z ^ (z >> 31);
    }
}

/* uniform in (0,1] */
static double unif(void) { return ((next64() >> 11) + 1) * 0x1.0p-53; }

/* places: root 0, its children 1..3, children of i >= 1: 2i+2 and 2i+3 */
static inline int64_t parent(int64_t i) { return i <= 3 ? 0 : (i - 2) / 2; }

/* number of places of depth <= l */
static int64_t count(int l) { return 1 + 3 * (((int64_t)1 << l) - 1); }

static double *q, *dq;
static uint8_t *b;

/* one explicit step of length h on the places 0..n-1 */
static void diffuse(int64_t n, double h) {
    double r = h / 3.0;
    memset(dq, 0, (size_t)n * sizeof *dq);
    for (int64_t i = 1; i < n; i++) {
        int64_t p = parent(i);
        double f = (b[i] | b[p]) ? 0.0 : r * (q[p] - q[i]);
        dq[i] += f;
        dq[p] -= f;
    }
    for (int64_t i = 0; i < n; i++) q[i] += dq[i];
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "use: %s u depth tmax samples seed [dt]\n", argv[0]);
        return 2;
    }
    double u = atof(argv[1]);
    int depth = atoi(argv[2]), tmax = atoi(argv[3]), samples = atoi(argv[4]);
    uint64_t seed = strtoull(argv[5], NULL, 10);
    double dt = argc > 6 ? atof(argv[6]) : 0.05;
    if (!(u > 0 && u <= 1) || depth < 3 || depth > 26 || tmax < 1 || !(dt > 0 && dt <= 0.2)) {
        fprintf(stderr, "bad parameters\n");
        return 2;
    }
    int steps = (int)lround(1.0 / dt);
    dt = 1.0 / steps;
    int64_t n = count(depth), links = n - 1;
    q = malloc((size_t)n * sizeof *q);
    dq = malloc((size_t)n * sizeof *dq);
    b = malloc((size_t)n);
    if (!q || !dq || !b) {
        fprintf(stderr, "no memory\n");
        return 1;
    }
    double rate = links / 3.0;
    for (int k = 0; k < samples; k++) {
        seed_rng(seed * 1000003ULL + (uint64_t)k);
        for (int64_t i = 0; i < n; i++) b[i] = unif() > u;
        b[0] = 0;
        memset(q, 0, (size_t)n * sizeof *q);
        q[0] = 1.0;
        int act = 3; /* q is 0 below this level */
        double next = -log(unif()) / rate, now = 0.0;
        for (int t = 1; t <= tmax; t++) {
            for (int j = 0; j < steps; j++) {
                /* keep two empty levels below the mass, for rings inside the step */
                while (act < depth) {
                    double m = 0;
                    for (int64_t i = count(act - 2); i < count(act); i++) m += q[i];
                    if (m == 0.0) break;
                    if (m < 1e-13 && act > 6) break;
                    act++;
                }
                int64_t na = count(act);
                diffuse(na, 0.5 * dt);
                double end = now + dt;
                while (next <= end) {
                    int64_t i = 1 + (int64_t)(unif() * links);
                    if (i > links) i = links;
                    int64_t p = parent(i);
                    if (b[i] != b[p]) {
                        uint8_t c = b[i];
                        b[i] = b[p];
                        b[p] = c;
                        double x = q[i];
                        q[i] = q[p];
                        q[p] = x;
                    }
                    next += -log(unif()) / rate;
                }
                now = end;
                diffuse(na, 0.5 * dt);
            }
            double h = 0, s2 = 0, mass = 0, leaf = 0;
            for (int64_t i = 0; i < n; i++) {
                double x = q[i];
                if (x > 0) {
                    h -= x * log(x);
                    s2 += x * x;
                    mass += x;
                    if (i >= count(depth - 2)) leaf += x;
                }
            }
            if (fabs(mass - 1) > 1e-6) {
                fprintf(stderr, "mass %g at t = %d\n", mass, t);
                return 1;
            }
            printf("%g %d %d %.8g %.8g %.3g\n", u, k, t, h, s2, leaf);
        }
        fflush(stdout);
    }
    return 0;
}
