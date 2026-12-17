/* sg.c : exact tests of inequalities for the symmetric Ising spin glass on small complete graphs (made-up weights only).
 *
 * n spins, every pair e has a coupling with an independent fair sign and a fixed strength, x_e = +-u_e = tanh(beta J_e), tau_e = u_e^2.
 * <.> = Gibbs mean for given signs, E = mean over the signs, G(a,b) = E <s_a s_b>^2.  u_e = 0 means no edge, so all graphs on n points
 * are covered.  An inequality that is linear in the law of each strength and holds for all u holds for every symmetric law of the couplings.
 *
 * Each test is a ratio left/right; the program climbs over u and prints the largest value found.
 *  1 one step      G_L(0,x) / sum_v tau_0v G_{L-0}(v,x)                 (<= 1 for all graphs would give G <= self-avoiding walks)
 *  2 one step, sum (chi_L(0) - 1) / sum_v tau_0v chi_{L-0}(v)
 *  3 walks         G(0,x) / sum over self-avoiding walks of prod tau
 *  4 ferromagnet   G(0,x) / <s_0 s_x> of the Ising ferromagnet with tanh K_e = tau_e
 *  5 planted       G(0,x) / E[ Zhat <s_0 s_x>^2 ],  Zhat = Z / (its mean)
 *  6 triple        - E <01><12><20> / sqrt(G01 G12 G20)                 (<= 0 would mean: the triple product has mean >= 0)
 *  7 tree graph    E <01>^2 <02>^2 / ( G01 G02 + sum_w G0w Gw1 Gw2 )
 *  8 four points   E <0123>^2 / ( G01 G23 + G02 G13 + G03 G12 + sum over pairings and w,z of G G G(w,z) G G )
 *  9 planted against ferromagnet   E[ Zhat <s_0 s_1>^2 ] / <s_0 s_1> of the ferromagnet of test 4
 * 10 key inequality, common point   ( E <01>^2 <12>^2 - E <01><12><02> ) / ( G01 G12 )
 * 11 key inequality, two pairs      ( E <01>^2 <23>^2 - E <01><23><0123> ) / ( G01 G23 )
 *    10 and 11 at most 0 would mean: E <A><B>( <AB> - <A><B> ) >= 0, "less frustration goes with larger squared correlations"
 * Usage: sg N TEST SEED CLIMBS CAP     CAP = largest u allowed (1 = every temperature)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MX 6
static unsigned long long rs;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (double)(rs >> 11) / 9007199254740992.0; }

static int n, ne, ea[16], eb[16], id[MX][MX];
static double tau_[16];

typedef struct { double G[MX][MX], P[MX][MX], tri, tree, four, k3, k4; } Res;

/* exact means on the points in mask (others are cut off) */
static void means(const double *u, int mask, Res *r) {
    memset(r, 0, sizeof *r);
    int fr[16], nf = 0, seen = 0, root = -1;
    for (int i = 0; i < n; i++) if (mask >> i & 1) { root = i; break; }
    if (root < 0) return;
    for (int e = 0; e < ne; e++) if ((mask >> ea[e] & 1) && (mask >> eb[e] & 1)) {
        if (ea[e] == root) seen |= 1 << e;            /* gauge: the star of the root is positive */
        else if (u[e] > 0) fr[nf++] = e;
    }
    long tot = 1L << nf;
    int sp[MX], ns = 0;
    for (int i = 0; i < n; i++) if ((mask >> i & 1) && i != root) sp[ns++] = i;
    double Zs = 0;
    for (long c = 0; c < tot; c++) {
        double x[16];
        for (int e = 0; e < ne; e++) x[e] = (seen >> e & 1) ? u[e] : 0;
        for (int k = 0; k < nf; k++) x[fr[k]] = (c >> k & 1) ? -u[fr[k]] : u[fr[k]];
        double Z = 0, C[MX][MX] = {{0}}, Q = 0;
        for (int s = 0; s < (1 << ns); s++) {
            int v[MX]; for (int i = 0; i < n; i++) v[i] = 1;
            for (int k = 0; k < ns; k++) if (s >> k & 1) v[sp[k]] = -1;
            double w = 1;
            for (int e = 0; e < ne; e++) if (x[e] != 0) w *= 1 + x[e] * v[ea[e]] * v[eb[e]];
            Z += w;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) C[i][j] += w * v[i] * v[j];
            if (n >= 4) Q += w * v[0] * v[1] * v[2] * v[3];
        }
        double Zh = Z / (1 << ns); Zs += Zh;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            double c2 = Z > 0 ? C[i][j] / Z : 0; C[i][j] = c2;
            r->G[i][j] += c2 * c2; r->P[i][j] += Zh * c2 * c2;
        }
        r->tri += C[0][1] * C[1][2] * C[0][2];
        r->tree += C[0][1] * C[0][1] * C[0][2] * C[0][2];
        r->k3 += C[0][1] * C[1][2] * (C[0][1] * C[1][2] - C[0][2]);
        if (n >= 4 && Z > 0) r->k4 += C[0][1] * C[2][3] * (C[0][1] * C[2][3] - Q / Z);
        if (Z > 0) r->four += (Q / Z) * (Q / Z);
    }
    for (int i = 0; i < n; i++) for (int j = i; j < n; j++) {
        int in = (mask >> i & 1) && (mask >> j & 1);
        r->G[i][j] = i == j ? in : in ? r->G[i][j] / tot : 0; r->G[j][i] = r->G[i][j];
        r->P[i][j] = i == j ? in : in ? r->P[i][j] / Zs : 0; r->P[j][i] = r->P[i][j];
    }
    r->tri /= tot; r->tree /= tot; r->four /= tot; r->k3 /= tot; r->k4 /= tot;
}

static double saw(int a, int b, int used) {
    if (a == b) return 1;
    double s = 0;
    for (int w = 0; w < n; w++) if (w != a && !(used >> w & 1)) s += tau_[id[a][w]] * (w == b ? 1 : saw(w, b, used | 1 << w));
    return s;
}

static double ising(int a, int b) {
    double Z = 0, C = 0;
    for (int s = 0; s < (1 << n); s++) {
        double w = 1;
        for (int e = 0; e < ne; e++) w *= 1 + tau_[e] * (((s >> ea[e]) ^ (s >> eb[e])) & 1 ? -1 : 1);
        Z += w; C += (((s >> a) ^ (s >> b)) & 1 ? -w : w);
    }
    return C / Z;
}

static double ratio(const double *u, int test) {
    Res f, c;
    int all = (1 << n) - 1;
    for (int e = 0; e < ne; e++) tau_[e] = u[e] * u[e];
    means(u, all, &f);
    double l = 0, r = 0;
    if (test == 1 || test == 2) {
        means(u, all & ~1, &c);
        for (int x = 1; x < (test == 1 ? 2 : n); x++) {
            l += f.G[0][x];
            for (int v = 1; v < n; v++) r += tau_[id[0][v]] * c.G[v][x];
        }
    } else if (test == 3) { l = f.G[0][1]; r = saw(0, 1, 1); }
    else if (test == 4) { l = f.G[0][1]; r = ising(0, 1); }
    else if (test == 5) { l = f.G[0][1]; r = f.P[0][1]; }
    else if (test == 6) { l = -f.tri; r = sqrt(f.G[0][1] * f.G[1][2] * f.G[0][2]); }
    else if (test == 7) { l = f.tree; r = f.G[0][1] * f.G[0][2]; for (int w = 0; w < n; w++) r += f.G[0][w] * f.G[w][1] * f.G[w][2]; }
    else if (test == 9) { l = f.P[0][1]; r = ising(0, 1); }
    else if (test == 10) { l = f.k3; r = f.G[0][1] * f.G[1][2]; }
    else if (test == 11) { l = f.k4; r = f.G[0][1] * f.G[2][3]; }
    else {
        static const int p[3][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}};
        l = f.four;
        for (int k = 0; k < 3; k++) {
            r += f.G[p[k][0]][p[k][1]] * f.G[p[k][2]][p[k][3]];
            for (int w = 0; w < n; w++) for (int z = 0; z < n; z++)
                r += f.G[p[k][0]][w] * f.G[p[k][1]][w] * f.G[w][z] * f.G[z][p[k][2]] * f.G[z][p[k][3]];
        }
    }
    return r > 1e-14 ? l / r : 0;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "sg N TEST SEED CLIMBS CAP\n"); return 1; }
    n = atoi(argv[1]); int test = atoi(argv[2]), climbs = atoi(argv[4]); double cap = atof(argv[5]);
    rs = 88172645463325252ULL ^ (strtoull(argv[3], 0, 10) * 1000003ULL + (unsigned long long)test * 7919ULL + (unsigned long long)n);
    for (int i = 0; i < 20; i++) rnd();
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { ea[ne] = i; eb[ne] = j; id[i][j] = id[j][i] = ne++; }
    double best = -1e9, bu[16] = {0};
    for (int c = 0; c < climbs; c++) {
        double u[16], st = .3, dens = .3 + .7 * rnd(), top = cap * (.2 + .8 * rnd());
        for (int e = 0; e < ne; e++) u[e] = rnd() < dens ? top * rnd() : 0;
        double cur = ratio(u, test);
        while (st > 1e-3) {
            int up = 0;
            for (int t = 0; t < 2 * ne; t++) {
                double w[16]; memcpy(w, u, sizeof w);
                if (rnd() < .5) { int e = (int)(rnd() * ne); w[e] += st * (2 * rnd() - 1); if (rnd() < .1) w[e] = rnd() < .5 ? 0 : cap; }
                else for (int e = 0; e < ne; e++) w[e] += st * .5 * (2 * rnd() - 1);
                for (int e = 0; e < ne; e++) { if (w[e] < 1e-4) w[e] = 0; if (w[e] > cap) w[e] = cap; }
                double v = ratio(w, test);
                if (v > cur + 1e-13) { cur = v; memcpy(u, w, sizeof w); up = 1; }
            }
            if (!up) st *= .6;
        }
        if (cur > best) { best = cur; memcpy(bu, u, sizeof bu); }
    }
    printf("n %d test %d cap %.2f climbs %d  largest %.9f  u", n, test, cap, climbs, best);
    for (int e = 0; e < ne; e++) printf(" %d%d:%.4f", ea[e], eb[e], bu[e]);
    printf("\n");
    return 0;
}
