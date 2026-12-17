/* dyson_check.c LAMBDA H KAPPA : section 2 of hierarchical-spin-glass-transition.md in the smallest case with a lower level.
   Half: m = 2 spins, lower field h g s1 s2, added field with covariance (Lambda/2) R^2; cascade with r = 2 levels (a_1 = 1/2, a_2 = 1).
   All means by Gauss-Hermite quadrature (x, y_0 in R^2, y_1 in R^2).  Normalised free energies (variances at one configuration taken off).
   (L=)  S(0) = Gamma(p(1)) + (m^2/(4 Lambda)) (1/2) sum int p'^2 dt - (Lambda/4) int D dt       must hold as an identity
   (U)   J <= 2 Gamma(p) + (N^2/(8 Lambda)) (1/2) sum v^2 + N kappa,  N = 4, J by simulation
   Also: a_(j+1) C_j <= H_j <= C_j, and the bound of point 2 for sum tr H_j^2 / r. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#ifndef Q
#define Q 18
#endif
static double X[Q], W[Q], Lam, h, kap;
static void nodes(void) {                       /* for the standard Gaussian: roots of He_Q by bisection between sign changes */
    int n = 0; double step = 1e-3;
    #define HE(x, d) ({ double x_ = (x), a_ = 1, b_ = x_; for (int i_ = 1; i_ < Q; i_++) { double c_ = x_ * b_ - i_ * a_; a_ = b_; b_ = c_; } *(d) = a_; b_; })
    double d, f = HE(-9.0, &d);
    for (double x = -9; x < 9 && n < Q; x += step) {
        double g = HE(x + step, &d);
        if ((f < 0) != (g < 0)) { double lo = x, hi = x + step, fl = f; for (int i = 0; i < 60; i++) { double mid = (lo + hi) / 2, v = HE(mid, &d); if ((v < 0) == (fl < 0)) lo = mid; else hi = mid; } X[n++] = (lo + hi) / 2; }
        f = g;
    }
    double fac = 1; for (int i = 2; i <= Q; i++) fac *= i;
    for (int i = 0; i < n; i++) { HE(X[i], &d); W[i] = fac / (Q * (double)Q * d * d); }
    double s = 0; for (int i = 0; i < n; i++) s += W[i]; if (n != Q || fabs(s - 1) > 1e-9) { printf("nodes wrong %d %g\n", n, s); exit(1); }
}
typedef struct { double S, mu[2], D, trH, viol; } Out;
static Out eval(double t, const double *p) {
    Out o = {0}; double sx = sqrt(h * h + (1 - t) * Lam / 4), s0 = sqrt(p[0]), s1 = sqrt(p[1] - p[0]), m1 = 0, m2 = 0, r1 = 0, r2 = 0;
    for (int i = 0; i < Q; i++) for (int a = 0; a < Q; a++) for (int b = 0; b < Q; b++) {
        double x = sx * X[i], w = W[i] * W[a] * W[b], y1 = s0 * X[a], y2 = s0 * X[b];
        double z = 0, M[2] = {0}, T = 0, MM = 0, TT = 0, H1[3] = {0}, V[3] = {0}, H2tr = 0;
        for (int c = 0; c < Q; c++) for (int e = 0; e < Q; e++) {
            double u = y1 + s1 * X[c], v = y2 + s1 * X[e], A = exp(x) * cosh(u + v), B = exp(-x) * cosh(u - v), Z = A + B;
            double As = exp(x) * sinh(u + v), Bs = exp(-x) * sinh(u - v), k = W[c] * W[e] * sqrt(Z / 2);
            double g1 = (As + Bs) / Z, g2 = (As - Bs) / Z, c12 = (A - B) / Z;
            double h11 = 1 - g1 * g1, h22 = 1 - g2 * g2, h12 = c12 - g1 * g2;
            z += k; M[0] += k * g1; M[1] += k * g2; T += k * c12; MM += k * (g1 * g1 + g2 * g2); TT += k * c12 * c12;
            H1[0] += k * h11; H1[1] += k * h22; H1[2] += k * h12; V[0] += k * g1 * g1; V[1] += k * g2 * g2; V[2] += k * g1 * g2;
            H2tr += k * (h11 * h11 + h22 * h22 + 2 * h12 * h12);
        }
        M[0] /= z; M[1] /= z; T /= z; MM /= z; TT /= z; H2tr /= z;
        for (int j = 0; j < 3; j++) { H1[j] /= z; V[j] /= z; }
        V[0] -= M[0] * M[0]; V[1] -= M[1] * M[1]; V[2] -= M[0] * M[1];
        double H0[3], C0[3]; for (int j = 0; j < 3; j++) H0[j] = H1[j] + V[j] / 2, C0[j] = H1[j] + V[j];       /* H_0 = E H_1 + a_1 Var M_1 */
        double q[3]; for (int j = 0; j < 3; j++) q[j] = H0[j] - C0[j] / 2;                                     /* a_1 C_0 <= H_0 */
        double low = (q[0] + q[1]) / 2 - sqrt((q[0] - q[1]) * (q[0] - q[1]) / 4 + q[2] * q[2]); if (low < o.viol) o.viol = low;
        o.trH += w * (H0[0] * H0[0] + H0[1] * H0[1] + 2 * H0[2] * H0[2] + H2tr) / 2;
        o.S += w * 2 * log(z); m1 += w * (M[0] * M[0] + M[1] * M[1]) / 2; m2 += w * MM / 2; r1 += w * (1 + T * T) / 2; r2 += w * (1 + TT) / 2;
    }
    o.S -= (1 - t) * Lam / 4 + p[1]; o.mu[0] = m1; o.mu[1] = m2; o.D = (r1 - m1 * m1 + r2 - m2 * m2) / 2;
    return o;
}
static double gauss(void) { double u = (random() + 0.5) / 2147483648.0, v = (random() + 0.5) / 2147483648.0; return sqrt(-2 * log(u)) * cos(2 * M_PI * v); }
int main(int argc, char **argv) {
    if (argc < 4) return 1;
    Lam = atof(argv[1]); h = atof(argv[2]); kap = atof(argv[3]); nodes(); srandom(3);
    double p[2] = {kap * 1.5, kap * 2}, p0[2] = {p[0], p[1]}, sq = 0, ID = 0; int n = 16; double dt = 1.0 / n, S0 = 0, worst = 0, vio = 0;
    for (int s = 0; s < n; s++) {                /* Runge-Kutta; the two integrals with Simpson's rule on the same points */
        double t = s * dt, q[2]; Out k1 = eval(t, p); if (s == 0) S0 = k1.S;
        for (int j = 0; j < 2; j++) q[j] = p[j] + dt / 2 * Lam / 2 * k1.mu[j]; Out k2 = eval(t + dt / 2, q);
        for (int j = 0; j < 2; j++) q[j] = p[j] + dt / 2 * Lam / 2 * k2.mu[j]; Out k3 = eval(t + dt / 2, q);
        for (int j = 0; j < 2; j++) q[j] = p[j] + dt * Lam / 2 * k3.mu[j]; Out k4 = eval(t + dt, q);
        for (int j = 0; j < 2; j++) { double c = Lam / 2; sq += dt / 6 * c * c * (k1.mu[j] * k1.mu[j] + 2 * k2.mu[j] * k2.mu[j] + 2 * k3.mu[j] * k3.mu[j] + k4.mu[j] * k4.mu[j]); p[j] += dt / 6 * c * (k1.mu[j] + 2 * k2.mu[j] + 2 * k3.mu[j] + k4.mu[j]); }
        ID += dt / 6 * (k1.D + 2 * k2.D + 2 * k3.D + k4.D);
        double b = 2 / kap + 2 * 4 / 2.0; if (k1.trH / b > worst) worst = k1.trH / b; if (k1.viol < vio) vio = k1.viol;
    }
    double G = eval(1, p).S, right = G + (4 / (4 * Lam)) * sq / 2 - Lam / 4 * ID, v2 = 0;
    for (int j = 0; j < 2; j++) v2 += (p[j] - p0[j]) * (p[j] - p0[j]);
    printf("Lambda %g h %g kappa %g: p(1) = %.4f %.4f, int D = %.4f\n (L=) left %.7f right %.7f difference %.1e\n", Lam, h, kap, p[0], p[1], ID, S0, right, S0 - right);
    printf(" smallest eigenvalue of H_0 - a_1 C_0: %.1e; trace sum / its bound: %.3f\n", vio, worst);
    double pz[2] = {1e-12, 2e-12}, Strue = eval(0, pz).S, J = 0, J2 = 0; int T = 400000;
    for (int s = 0; s < T; s++) {
        double g[4][4], a = h * gauss(), b = h * gauss(), z = 0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) g[i][j] = gauss() * sqrt(Lam) / 4;
        for (int c = 0; c < 16; c++) { double e = 0; int sp[4]; for (int i = 0; i < 4; i++) sp[i] = c >> i & 1 ? 1 : -1; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) e += g[i][j] * sp[i] * sp[j]; z += exp(e + a * sp[0] * sp[1] + b * sp[2] * sp[3]); }
        double f = log(z / 16) - Lam / 2; J += f; J2 += f * f;
    }
    J /= T; double err = sqrt((J2 / T - J * J) / T), up = 2 * G + (16 / (8 * Lam)) * v2 / 2 + 4 * kap;
    printf(" (U) J = %.4f +- %.4f <= %.4f;  J - 2S = %.4f, bound (Lambda/2) int D + 2 N kappa = %.4f;  W = %.4f\n", J, err, up, J - 2 * Strue, Lam / 2 * ID + 8 * kap, (J - 2 * Strue) * 2 / Lam);
}
