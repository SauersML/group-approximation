/* wall_check.c SAMPLES : near ties along a wall, on small graphs with Gaussian couplings.
   J = sqrt(1-t) J1 + sqrt(t) J2, J' = sqrt(1-t) J1 + sqrt(t) J3.  s, s' two copies for J, u, u' two copies for J'.
   w = (s - s')/2 and v = (u - u')/2 as vectors over the bonds: w_e = s_e on the wall W between s and s', 0 elsewhere.
   (1)  E (v.w)^2  <=  0.4 E |V|^(3/2) / (beta sqrt t),                       V = wall between u and u'
   (2)  E (v.w)^2 / (|V||W|) ; V, W not empty, |V| <= |W|   <=  0.4 E |V|^(-1/2) ; V not empty  / (beta sqrt t)
   (3)  given all couplings, the mean of (v.w)^2 is 1/4 sum_(e,f) Cov_J(s_e,s_f) Cov_J'(s_e,s_f)  (identity, checks the program)
   Spins are summed completely, only the couplings are sampled. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#define MAXE 12
static double gauss(void) { double u = (random() + 0.5) / 2147483648.0, v = (random() + 0.5) / 2147483648.0; return sqrt(-2 * log(u)) * cos(2 * M_PI * v); }
static int n, m, A[MAXE], B[MAXE], S, sg[64][MAXE];
static void law(const double *J, double beta, double *p) {
    double Z = 0; for (int c = 0; c < S; c++) { double e = 0; for (int i = 0; i < m; i++) e += J[i] * sg[c][i]; p[c] = exp(beta * e); Z += p[c]; }
    for (int c = 0; c < S; c++) p[c] /= Z;
}
static void test(const char *name, int samples, double beta, double t) {
    S = 1 << (n - 1); srandom(9);
    for (int c = 0; c < S; c++) for (int i = 0; i < m; i++) { int a = A[i] ? (c >> (A[i] - 1) & 1) : 0, b = B[i] ? (c >> (B[i] - 1) & 1) : 0; sg[c][i] = a == b ? 1 : -1; }
    double l1 = 0, r1 = 0, l2 = 0, r2 = 0, idmax = 0, d1 = 0, q1 = 0, d2 = 0, q2 = 0, c0 = 0.4 / (beta * sqrt(t));
    for (int k = 0; k < samples; k++) {
        double J[MAXE], K[MAXE], p[64], q[64]; for (int i = 0; i < m; i++) { double a = gauss(); J[i] = sqrt(1 - t) * a + sqrt(t) * gauss(); K[i] = sqrt(1 - t) * a + sqrt(t) * gauss(); }
        law(J, beta, p); law(K, beta, q); double mean = 0, o1 = r1, o2 = l2, o3 = r2;
        for (int a = 0; a < S; a++) for (int b = 0; b < S; b++) {
            double pq = q[a] * q[b]; int V = 0; for (int i = 0; i < m; i++) V += sg[a][i] != sg[b][i];
            if (!V) continue;
            r1 += pq * pow(V, 1.5); r2 += pq / sqrt(V);
            for (int c = 0; c < S; c++) for (int d = 0; d < S; d++) {
                int W = 0, x = 0; for (int i = 0; i < m; i++) if (sg[c][i] != sg[d][i]) { W++; if (sg[a][i] != sg[b][i]) x += sg[a][i] * sg[c][i]; }
                if (!W) continue;
                double w = pq * p[c] * p[d] * x * x; mean += w; if (V <= W) l2 += w / (V * (double)W);
            }
        }
        l1 += mean; double id = 0, x1 = mean - c0 * (r1 - o1), x2 = l2 - o2 - c0 * (r2 - o3); d1 += x1; q1 += x1 * x1; d2 += x2; q2 += x2 * x2;
        for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) {
            double a = 0, b = 0, c = 0, d = 0, e = 0, f = 0;
            for (int s = 0; s < S; s++) { a += p[s] * sg[s][i] * sg[s][j]; b += p[s] * sg[s][i]; c += p[s] * sg[s][j]; d += q[s] * sg[s][i] * sg[s][j]; e += q[s] * sg[s][i]; f += q[s] * sg[s][j]; }
            id += (a - b * c) * (d - e * f) / 4;
        }
        if (fabs(id - mean) > idmax) idmax = fabs(id - mean);
    }
    double c = c0, N = samples, z1 = d1 / N / sqrt((q1 / N - d1 * d1 / N / N) / N), z2 = d2 / N / sqrt((q2 / N - d2 * d2 / N / N) / N);
    printf("%-22s beta %4.1f t %.2f: (1) %.5f <= %.5f   (2) %.5f <= %.5f   (3) error %.0e  left - right in standard errors %.1f %.1f%s\n", name, beta, t, l1 / samples, c * r1 / samples, l2 / samples, c * r2 / samples, idmax, z1, z2, z1 > 4 || z2 > 4 ? "  VIOLATED" : "");
}
int main(int argc, char **argv) {
    int samples = argc > 1 ? atoi(argv[1]) : 20000;
    int g1[][2] = {{0,1}}, g2[][2] = {{0,1},{1,2},{2,3},{3,0}}, g3[][2] = {{0,1},{1,2},{2,3},{3,0},{0,2},{1,3}};
    double be[] = {1, 4, 16}, ts[] = {1, 0.5, 0.05};
    for (int g = 0; g < 3; g++) {
        n = g ? 4 : 2; m = g == 0 ? 1 : g == 1 ? 4 : 6;
        for (int i = 0; i < m; i++) { A[i] = g == 0 ? g1[i][0] : g == 1 ? g2[i][0] : g3[i][0]; B[i] = g == 0 ? g1[i][1] : g == 1 ? g2[i][1] : g3[i][1]; }
        for (int b = 0; b < 3; b++) for (int t = 0; t < 3; t++) test(g == 0 ? "one bond" : g == 1 ? "square" : "all bonds on 4 points", samples, be[b], ts[t]);
    }
}
