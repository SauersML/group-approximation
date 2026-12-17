/* Inequality (I) of what-the-run-has-to-show.md: C(u_{j+1}) > T_j on every cell, for one or more degrees.
 *   cert_run param FILE d d ...   looks for parameters (floating point) and writes them
 *   cert_run run   FILE           reads them and does the certified run; it chooses nothing by itself
 * FILE has for each degree a line "d lines" and then one line for each i = 1, 2, ...: tau l0 k1 k2 a b.
 * The first four belong to the window at u_i = i/500 (n = 20 time cells), the last two to the energy for the cell j = i-1:
 * kap = 0.03 + 0.04 a, th = sqrt(2 l2 kap), x = exp(-6.6 + 0.13 b) and b(m1,m2) = max(0, (sqrt(m/(x c)) - 1)/(m+1)), c = m1 + (2d/D) m2.
 * Window: cert_window.h. Energy: section 2 of the text. There every sum has terms >= 0 only, so floating point has a relative error below
 * 1e-10; SLACK = 1e-9 is taken off. The integrals over t are of convex functions: midpoint rule <= integral <= trapezoid rule. */
#include "cert_window.h"
#define W 0.002
#define STEP 10          /* parameters of the window every STEP cells, in between linear */
#define NC 20
#define SLACK 1e-9
#define MT 40000
#define CAP 420
#define DM 71
static double lbin[DM + 1][DM + 1];

/* lower and upper masses of (m1,m2), without weight and with weight n/d */
static double PL[2][DM][CAP], PU[2][DM][CAP], rho_;
static void law(int d) {
    int D1 = d - 1; double e = 1.0 / (D1 - 1), G1 = 1 - pow(D1, -e);
    static double I[2][DM + 1], q[2][DM], pw[2][DM + 1][CAP];
    rho_ = (1 - pow(D1, -2 * e)) / 2;
    for (int k = 0; k <= DM; k++) lbin[k][0] = lbin[k][k] = 1;
    for (int n = 1; n <= DM; n++) for (int k = 1; k < n; k++) lbin[n][k] = lbin[n - 1][k - 1] + lbin[n - 1][k];
    /* I[0] <= int (G1-G)^k dt <= I[1] */
    memset(I, 0, sizeof I);
    for (int i = 0; i <= 2 * MT; i++) {
        double t = i / (2.0 * MT), x = i == 2 * MT ? 0 : mx(0, pow(1 + (D1 - 1) * t, -e) - (1 - G1)), p = 1; int odd = i & 1;
        for (int k = 0; k <= d; k++) { if (odd) I[0][k] += p / MT; else I[1][k] += p / MT * (i == 0 || i == 2 * MT ? 0.5 : 1); p *= x; }
    }
    I[0][0] = I[1][0] = 1;
    for (int m = 0; m < 2; m++) for (int k = 0; k <= D1; k++) {   /* m = 0 lower: subtract the upper integral */
        double v = k ? pow(G1, k) - I[1 - m][k] : 0; q[m][k] = lbin[D1][k] * pow(1 - G1, D1 - k) * mx(0, m ? v * (1 + 1e-10) + 1e-18 : v * (1 - 1e-10) - 1e-18);
    }
    memset(PL, 0, sizeof PL); memset(PU, 0, sizeof PU);
    for (int m = 0; m < 2; m++) {
        double th[DM] = {0};
        for (int k = 0; k <= D1; k++) for (int j = 0; j <= k; j++) th[j] += q[m][k] * lbin[k][j] * pow(0.5, k);
        memset(pw[m], 0, sizeof pw[m]); pw[m][0][0] = 1;
        for (int r = 1; r <= d; r++) for (int a = 0; a < CAP; a++) if (pw[m][r - 1][a] > 0) for (int j = 0; j <= D1 && a + j < CAP; j++) pw[m][r][a + j] += pw[m][r - 1][a] * th[j];
        for (int n = 1; n <= d; n++) {
            double v = pow(G1, n) - I[1 - m][n]; v = lbin[d][n] * mx(0, m ? v * (1 + 1e-10) + 1e-18 : v * (1 - 1e-10) - 1e-18);
            for (int m1 = 0; m1 <= n; m1++) for (int a = 0; a < CAP; a++) {
                double p = v * lbin[n][m1] * pow(0.5, n) * pw[m][d - n][a]; if (p < 1e-40) continue;
                double (*T)[DM][CAP] = m ? PU : PL; T[0][m1][a] += p; T[1][m1][a] += p * n / d; }
        }
    }
}
/* energy constants for theta parameter kap and multiplier x: M (upper) and Gam (upper) */
#define NK 15
#define NX 45
static double Pi_, Lam_, M_[2], G_[2];   /* [0] lower, [1] upper bound */
static double kapv(int i) { return 0.03 + 0.04 * i; }
static double xv(int i) { return exp(-6.6 + 0.13 * i); }
static void curve(int d, double kap, double x) {
    double D1 = d - 1, l2 = 1 - 2 * sqrt(D1) / d, th = sqrt(2 * l2 * kap), good[2] = {0, 0}, G[2] = {0, 0};
    Pi_ = 1 - kap * (1 - rho_);
    Lam_ = kap < 1 && th < 1 + l2 / 2 ? (2 + l2 - 2 * th) / (2 * l2) + 2 * rho_ : -1;
    for (int m1 = 0; m1 <= d; m1++) for (int a = 0; a < CAP; a++) {
        int m = m1 + a; if (!m || PU[0][m1][a] == 0) continue;
        double c = m1 + 2 * d / D1 * a, b = mx(0, (sqrt(m / (x * c)) - 1) / (m + 1)); if (b == 0) continue;
        double r = (1 + b) / (1 + b * (m + 1)), lo = (1 - kap) * PL[0][m1][a] + PL[1][m1][a], up = (1 - kap) * PU[0][m1][a] + PU[1][m1][a];
        good[0] += lo * (1 - r); good[1] += up * (1 - r); G[0] += lo * b * c; G[1] += up * b * c;
    }
    M_[1] = 1 - good[0] / Pi_ * (1 - SLACK); M_[0] = 1 - good[1] / Pi_ * (1 + SLACK);
    G_[1] = G[1] / Pi_ * (1 + SLACK); G_[0] = G[0] / Pi_ * (1 - SLACK);
}
static double Cv(int d, double v, int up) {              /* up = 0: lower bound of C(v), up = 1: upper bound */
    double l2 = 1 - 2 * sqrt(d - 1.0) / d, M = M_[1 - up], A_ = M + v * (1 - M);
    if (Lam_ <= 0) return -1;
    return Pi_ * (1 - A_) / (Lam_ + Pi_ * A_ * G_[1 - up]) / (2 * l2) * (up ? 1 + 4 * SLACK : 1 - 4 * SLACK);
}
static double best4(double *w) {                         /* w = tau, l0, k1, k2; coarse search with 10 cells */
    double st[4] = {0.08, 0.08, 0.04, 0.12}, v = gain(w[0], w[1], w[2], w[3], 10);
    for (int r = 0; r < 4; r++) {
        for (int go = 1, it = 0; go && it < 12; it++) { go = 0;
            for (int k = 0; k < 4; k++) for (int sg = -1; sg <= 1; sg += 2) {
                double z[4]; memcpy(z, w, sizeof z); z[k] += sg * st[k];
                if (z[0] < 0.05 || z[0] > 2.5 || z[1] < 0 || z[3] < 0 || z[3] > 1.3 || z[2] < 0.5 || z[2] > 1.5) continue;
                double q = gain(z[0], z[1], z[2], z[3], 10); if (q > v + 1e-7) { v = q; memcpy(w, z, sizeof z); go = 1; } } }
        for (int k = 0; k < 4; k++) st[k] /= 2;
    }
    return v;
}
static void degree(int d, FILE *f, int param) {
    static double P[60][4], Z[502][6], h[502], T[502]; double l2 = 1 - 2 * sqrt(d - 1.0) / d, V = 2 * l2, h1 = (d - 2.0) / d * log(d - 1.0), u1;
    int nP = 0, last = -1, nZ = 0; double w[4] = {0.8, 0.75 * log(d - 1.0), 1, 0.7};
    law(d);
    if (param) {
        CERT = 0;
        for (int i = 0; i <= 50; i++) { double u = i ? i * STEP * W : W; setup(d, u); double g = best4(w); memcpy(P[nP++], w, sizeof w); if (u * h1 * g > 1.02 * V && i > 1) break; }
        CERT = 1; nZ = 500;
        for (int i = 1; i <= nZ; i++) { int c = i / STEP; if (c >= nP - 1) c = nP - 2; double t = (double)i / STEP - c; if (t > 1) t = 1;
            for (int k = 0; k < 4; k++) Z[i][k] = floor(1e6 * ((1 - t) * P[c][k] + t * P[c + 1][k]) + 0.5) / 1e6; }
    } else { if (fscanf(f, "%d", &nZ) != 1 || nZ > 500) exit(3); for (int i = 1; i <= nZ; i++) for (int k = 0; k < 6; k++) if (fscanf(f, "%lf", &Z[i][k]) != 1) exit(3); }
    h[0] = 0;
    for (int i = 1; i <= nZ; i++) {
        u1 = i * W; setup(d, u1); double g = mx(1, gain(Z[i][0], Z[i][1], Z[i][2], Z[i][3], NC));
        h[i] = mx(h[i - 1], u1 * h1 * g * (1 - 1e-12)); if (h[i] >= V * (1 + 1e-12)) { last = i; break; }
    }
    if (last < 0) { printf("d %d FAILED: h does not reach 2 l2\n", d); return; }
    T[last] = 0; for (int i = last - 1; i >= 0; i--) T[i] = T[i + 1] + W * (1 - h[i] / V) * (1 + 1e-12) + 1e-15;
    if (param) {
        for (int i = 1; i <= last; i++) Z[i][4] = -1;
        static double best[502]; for (int i = 0; i < 502; i++) best[i] = -9;
        for (int a = 0; a < NK; a++) for (int b = 0; b < NX; b++) { curve(d, kapv(a), xv(b));
            for (int i = 1; i <= last; i++) { double c = Cv(d, i * W, 0); if (c > best[i]) { best[i] = c; Z[i][4] = a; Z[i][5] = b; } } }
        nZ = last + 5 > 500 ? 500 : last + 5; for (int i = last + 1; i <= nZ; i++) for (int k = 4; k < 6; k++) Z[i][k] = Z[last][k];
        fprintf(f, "%d %d\n", d, nZ); for (int i = 1; i <= nZ; i++) fprintf(f, "%.6f %.6f %.6f %.6f %.0f %.0f\n", Z[i][0], Z[i][1], Z[i][2], Z[i][3], Z[i][4], Z[i][5]);
        printf("d %2d parameters written, %d lines\n", d, nZ); fflush(stdout); return;
    }
    double low = 9; int at = 0, ok = 1; char ex[3][200];
    for (int j = 0; j < last; j++) {
        curve(d, kapv((int)Z[j + 1][4]), xv((int)Z[j + 1][5])); double c = Cv(d, (j + 1) * W, 0);
        if (c - T[j] < low) { low = c - T[j]; at = j; } if (!(c > T[j])) ok = 0;
    }
    for (int e = 0; e < 3; e++) { int j = e == 0 ? 0 : e == 1 ? 50 : 150; if (j >= last) j = last - 1; double v = e == 0 ? 0 : e == 1 ? 0.1 : 0.3;
        curve(d, kapv((int)Z[j + 1][4]), xv((int)Z[j + 1][5]));
        snprintf(ex[e], 200, "   v %.1f (line %d) Pi %.8f  M [%.8f, %.8f]  Gam [%.7f, %.7f]  C [%.8f, %.8f]", v, j + 1, Pi_, M_[0], M_[1], G_[0], G_[1], Cv(d, v, 0), Cv(d, v, 1)); }
    printf("d %2d %s  smallest margin %.5f at v = %.3f   T_0 %.5f  h = 2 l2 at u = %.3f  h(.1) %.5f h(.2) %.5f h(.3) %.5f\n   rho %.10f\n%s\n%s\n%s\n",
           d, ok ? "passes" : "FAILS ", low, at * W, T[0], last * W, h[50], h[100 < last ? 100 : last], h[150 < last ? 150 : last], rho_, ex[0], ex[1], ex[2]);
    fflush(stdout);
}
int main(int argc, char **argv) {
    volatile double one = 1, three = 3; fesetround(FE_UPWARD); double a = one / three; fesetround(FE_DOWNWARD); double b = one / three; fesetround(FE_TONEAREST);
    if (!(a > b)) { printf("ERROR: rounding modes do not work here\n"); return 2; }
    int par = argc > 2 && !strcmp(argv[1], "param"); FILE *f = fopen(argv[2], par ? "w" : "r"); if (!f) return 2;
    if (par) for (int i = 3; i < argc; i++) degree(atoi(argv[i]), f, 1);
    else { int d; while (fscanf(f, "%d", &d) == 1) degree(d, f, 0); }
    fclose(f); return 0;
}
