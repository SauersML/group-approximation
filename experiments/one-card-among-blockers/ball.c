/* Entropy rate h(u) of one card among blockers on the 3-regular tree.
 *
 * Every link rings at rate 1/3. A ring exchanges what is on its two ends.
 * Blockers sit independently with probability 1-u on every place, except on the
 * place of the card Z. Given all paths of the blockers, the law q of Z spreads
 * by diffusion over links between free places, and blockers that pass carry it
 * along. h(u) = lim -(1/t) log q_t(Z_t).
 *
 * The program follows Z and keeps only the places within distance r of Z. Mass
 * of q that leaves this ball is lost; places that enter it are blocked with
 * probability 1-u and carry no mass. The rate at which the mass in the ball
 * decays is h_r(u). Losing mass can only make the rate larger, so h_r should
 * come down to h as r grows (up to the error from the fresh places).
 *
 * Known exactly: h(1) = log(2)/3 = 0.231049. In every run Z moves once per unit
 * of time, and by its own clock u times per unit of time.
 *
 * Use:    ball u r time seed [steps per unit of time, default 20]
 * Output: u r time steps h_r error moves own
 *         error = standard error from 40 batches
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BATCHES 40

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

/* places: 0 = Z, its neighbours 1..3, children of i >= 1: 2i+2 and 2i+3 */
static inline int parent(int i) { return i <= 3 ? 0 : (i - 2) / 2; }

static int n;
static double u, *q, *q2, *dq;
static uint8_t *b, *b2;
static int *map[4]; /* map[a][new place] = old place, when Z moves to a; -1 = fresh */

static void make_maps(void) {
    for (int a = 1; a <= 3; a++) {
        int *m = map[a];
        m[0] = a;
        m[1] = 2 * a + 2;
        m[2] = 2 * a + 3;
        m[3] = 0;
        for (int i = 4; i < n; i++) {
            int p = parent(i), second = i & 1; /* children 2p+2 (even), 2p+3 (odd) */
            if (p == 3) { /* the two other neighbours of the old place of Z */
                int first = a == 1 ? 2 : 1;
                int last = a == 3 ? 2 : 3;
                m[i] = second ? last : first;
            } else {
                int old = m[p] < 0 ? -1 : 2 * m[p] + 2 + second;
                m[i] = old < n ? old : -1;
            }
        }
    }
}

static void recentre(int a) {
    const int *m = map[a];
    for (int i = 0; i < n; i++) {
        if (m[i] >= 0) {
            b2[i] = b[m[i]];
            q2[i] = q[m[i]];
        } else {
            b2[i] = unif() > u;
            q2[i] = 0;
        }
    }
    double *x = q;
    q = q2;
    q2 = x;
    uint8_t *y = b;
    b = b2;
    b2 = y;
}

static void diffuse(double h) {
    double c = h / 3.0;
    memset(dq, 0, (size_t)n * sizeof *dq);
    for (int i = 1; i < n; i++) {
        int p = parent(i);
        double f = (b[i] | b[p]) ? 0.0 : c * (q[p] - q[i]);
        dq[i] += f;
        dq[p] -= f;
    }
    for (int i = 0; i < n; i++) q[i] += dq[i];
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "use: ball u r time seed [steps]\n");
        return 2;
    }
    u = atof(argv[1]);
    int r = atoi(argv[2]);
    long time = atol(argv[3]);
    uint64_t seed = strtoull(argv[4], NULL, 10);
    int steps = argc > 5 ? atoi(argv[5]) : 20;
    if (!(u > 0 && u <= 1) || r < 2 || r > 20 || time < BATCHES || steps < 5) {
        fprintf(stderr, "bad parameters\n");
        return 2;
    }
    n = 1 + 3 * ((1 << r) - 1);
    q = calloc((size_t)n, sizeof *q);
    q2 = calloc((size_t)n, sizeof *q2);
    dq = calloc((size_t)n, sizeof *dq);
    b = calloc((size_t)n, 1);
    b2 = calloc((size_t)n, 1);
    for (int a = 1; a <= 3; a++) map[a] = malloc((size_t)n * sizeof(int));
    if (!q || !q2 || !dq || !b || !b2 || !map[1] || !map[2] || !map[3]) {
        fprintf(stderr, "no memory\n");
        return 1;
    }
    make_maps();
    seed_rng(seed);
    for (int i = 1; i < n; i++) b[i] = unif() > u;
    q[0] = 1.0;

    long batch = time / BATCHES, burn = time / 10 + 100;
    double dt = 1.0 / steps, rate = (n - 1) / 3.0, wait = -log(unif()) / rate;
    double sum = 0, sum2 = 0, part = 0;
    long moves = 0, own = 0;
    for (long t = -burn; t < batch * BATCHES; t++) {
        for (int j = 0; j < steps; j++) {
            diffuse(0.5 * dt);
            double left = dt;
            while (wait <= left) {
                left -= wait;
                int i = 1 + (int)(unif() * (n - 1));
                if (i > n - 1) i = n - 1;
                int p = parent(i);
                if (b[i] != b[p]) {
                    uint8_t c = b[i];
                    b[i] = b[p];
                    b[p] = c;
                    double x = q[i];
                    q[i] = q[p];
                    q[p] = x;
                    if (p == 0) { /* a blocker took the place of Z */
                        recentre(i);
                        if (t >= 0) moves++;
                    }
                } else if (p == 0) { /* free neighbour: Z moves by its own clock */
                    recentre(i);
                    if (t >= 0) {
                        moves++;
                        own++;
                    }
                }
                wait = -log(unif()) / rate;
            }
            wait -= left;
            diffuse(0.5 * dt);
        }
        double m = 0;
        for (int i = 0; i < n; i++) m += q[i];
        if (!(m > 0)) {
            fprintf(stderr, "mass lost at time %ld\n", t);
            return 1;
        }
        for (int i = 0; i < n; i++) q[i] /= m;
        if (t >= 0) {
            part -= log(m);
            if ((t + 1) % batch == 0) {
                double x = part / batch;
                sum += x;
                sum2 += x * x;
                part = 0;
            }
        }
    }
    double mean = sum / BATCHES;
    double var = (sum2 / BATCHES - mean * mean) * BATCHES / (BATCHES - 1.0);
    double total = (double)batch * BATCHES;
    printf("%g %d %ld %d %.6f %.6f %.4f %.4f\n", u, r, batch * BATCHES, steps, mean,
           sqrt(var > 0 ? var / BATCHES : 0), moves / total, own / total);
    return 0;
}
