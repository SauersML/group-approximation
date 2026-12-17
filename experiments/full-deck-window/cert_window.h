/* Certified lower bound for J(u) / ((uD/d) (1-1/D) log D) =: gain(u), text: what-the-run-has-to-show.md, section 1, with l constant on cells.
 *
 * MASSES. For a card s (from p or from c) and a class of histories: mean of H(place of s) on that class. H is harmonic and a card
 * alone is a simple random walk whatever the blockers do, so E[H(X_tau); E] = E[H(X_t); E] for events E known at time t. So only the masses
 * AT the first and at the second visible ring are needed.
 *
 * PHASE A, before the first visible ring. Holes p, c. 2D outer links of three types k: 0 p-parent, 1 p-other child (D-1), 2 c-child (D).
 * State (n0,n1,n2; place): n_k = number of type-k links that have rung (all invisibly), place = P, C or O_k (gone through a type-k link).
 *  fresh link: the other end is blocked with chance exactly 1-U, independent of everything so far (its content comes from its own branch).
 *  used link: the free content put there is still there unless a ring inside the branch came: blocked with chance <= vis(t) =
 *  (1-U)(1-exp(-Dt/d)). Card in O_k: share of its H-mass still at the first place w is >= ret_k(t) = exp(-(D/d + g_k)t).
 *  drift of H in O_k (link to the hole left out): between 0 and g_0 = (D-1)/(dD) for k = 0, between -(D-1)/d and 0 for k = 1, 2.
 *  LOWER system: used rings are kept only as far as they are surely invisible. UPPER system: they count as invisible with weight 1,
 *  a card in O_k both stays and returns. More than JM used links: only in the upper system, class Z, every weight 1.
 * PHASE B, after the first visible ring at type k in cell i. Holes h1, h2, not neighbours; one place, mid, lies between them (two OLD
 *  links). CLEAN: no invisible ring at all so far: exact; old link blocked with chance >= 1 - U(1-exp(-(d-2)t/d)).
 *  NOT CLEAN: only the possible loss is counted, upper system, state (q; place): q = used hole links (last class: every weight 1),
 *  place = h1, h2, U1, D1, D2 (parts of the tree that touch one hole, from above or below), MID (touches both), W (unknown).
 *  A ring at a hole link is invisible with weight U and q -> q+1; each used link and each old link has the extra weight 1-U. Drift outside: at most g for each hole that is a child of the place.
 * Linear systems: uniformization, all numbers >= 0, rounded down for the lower and up for the upper system. */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#pragma STDC FENV_ACCESS ON

#define JM 3
#define QM 3
#define NTERM 24
#define MAXS 400
#define MAXE 6000
enum { DOWN = 0, UP = 1 };
static double D, d_, U, dl, g0;
static double Hw[3], phi[3], cn[3];
static int CERT = 1;
static double wid(double x, int m) { return CERT ? (m == UP ? x * (1 + 1e-12) : x * (1 - 1e-12)) : x; } /* x >= 0 */
static double Al(double l) { return l + 1 - exp(-l); }
static double Bl(double l) { return l - 1 + exp(l); }
static double mx(double a, double b) { return a > b ? a : b; }
static double mn(double a, double b) { return a < b ? a : b; }

struct sys { int n, ne; int fr[MAXE], to[MAXE]; double v[MAXE], loss[MAXS]; };
static void add(struct sys *s, int f, int t, double v) {
    if (v == 0) return;
    if (v < 0 || s->ne >= MAXE) { printf("ERROR entry\n"); exit(2); }
    s->fr[s->ne] = f; s->to[s->ne] = t; s->v[s->ne++] = v;
}
/* x <- exp(hQ) x, in <- integral of the solution over the step */
static void flow(struct sys *s, double h, double *x, double *in, int mode) {
    static double y[MAXS], z[MAXS], o[MAXS], dg[MAXS], w[MAXE];
    double L = 0;
    for (int i = 0; i < s->n; i++) L = mx(L, s->loss[i]);
    L = mx(L * 1.0000001, 0.5);
    for (int i = 0; i < s->n; i++) { double a = 1 - s->loss[i] / L; dg[i] = mx(0, mode == UP ? a + (CERT ? 1e-14 : 0) : a - (CERT ? 1e-14 : 0)); }
    for (int e = 0; e < s->ne; e++) w[e] = wid(s->v[e] / L, mode);
    double p[NTERM + 1], tail[NTERM + 1], q = exp(-L * h), sum = 0;
    for (int k = 0; k <= NTERM; k++) { p[k] = q; q *= L * h / (k + 1); }
    double rest = p[NTERM];                             /* sum of p[k], k > NTERM, is below p[NTERM] because L h <= 1.5 */
    if (L * h > 1.5) { printf("ERROR step\n"); exit(2); }
    for (int k = NTERM; k >= 0; k--) { tail[k] = sum + (mode == UP ? rest : 0); sum += p[k]; }  /* chance of more than k */
    if (CERT) fesetround(mode == UP ? FE_UPWARD : FE_DOWNWARD);
    for (int i = 0; i < s->n; i++) { y[i] = x[i]; o[i] = 0; in[i] = 0; }
    for (int k = 0; k <= NTERM; k++) {
        double a = wid(p[k], mode), b = wid(tail[k] / L, mode);
        for (int i = 0; i < s->n; i++) { o[i] += a * y[i]; in[i] += b * y[i]; }
        if (k == NTERM) break;
        for (int i = 0; i < s->n; i++) z[i] = dg[i] * y[i];
        for (int e = 0; e < s->ne; e++) z[s->to[e]] += w[e] * y[s->fr[e]];
        memcpy(y, z, sizeof(double) * s->n);
    }
    if (mode == UP && CERT) {                           /* terms beyond NTERM: p falls by 1.5/25 or more per term, the sum of the entries of y grows by a factor below 4 */
        double m = 0; for (int i = 0; i < s->n; i++) m += y[i];
        for (int i = 0; i < s->n; i++) { o[i] += 2 * rest * m; in[i] += 2 * rest * m; }
    }
    memcpy(x, o, sizeof(double) * s->n);
    fesetround(FE_TONEAREST);
}

/* ---- phase A states ---- */
static int idA[2][JM + 2][JM + 2], nA; static int NN[64][3];
#define SA(c, l) (5 * (c) + (l))
static void listA(void) {
    nA = 0; memset(idA, -1, sizeof idA);
    for (int j = 0; j <= JM; j++) for (int a = 0; a <= 1 && a <= j; a++) for (int b = 0; b <= j - a; b++) {
        int c = j - a - b; idA[a][b][c] = nA; NN[nA][0] = a; NN[nA][1] = b; NN[nA][2] = c; nA++; }
}
static int sideof(int k) { return k == 2 ? 1 : 0; }
/* ---- phase B states: 0,1 clean h1,h2; then 7 places for q = 0..QM ---- */
enum { H1, H2, U1, D1, D2, MID, WW };
#define SB(q, l) (2 + 7 * (q) + (l))
#define NB (2 + 7 * (QM + 1))
struct lk { int hole; double m, n; int old, to; };
static int links(int k, struct lk *L) {
    int c = 0;
    if (k == 0) { L[c++] = (struct lk){0, 1 / D, 1, 1, MID}; L[c++] = (struct lk){0, D, 1, 0, U1}; L[c++] = (struct lk){0, 1 / D, D - 1, 0, D1}; }
    if (k == 1) { L[c++] = (struct lk){0, D, 1, 1, MID}; L[c++] = (struct lk){0, 1 / D, D, 0, D1}; }
    if (k == 2) { L[c++] = (struct lk){0, 1 / D, 1, 1, MID}; L[c++] = (struct lk){0, D, 1, 0, U1}; L[c++] = (struct lk){0, 1 / D, D - 1, 0, D1}; }
    L[c++] = (struct lk){1, D, 1, 1, MID}; L[c++] = (struct lk){1, 1 / D, D, 0, D2};
    return c;
}
static void buildB(struct sys *s, int off, int k) {
    struct lk L[6]; int nl = links(k, L);
    for (int q = -1; q <= QM; q++) for (int l = 0; l < 7; l++) {
        int me = off + (q < 0 ? l : SB(q, l)), up = q < QM ? q + 1 : QM; if (q < 0) up = 1;
        if (q < 0 && l > 1) continue;
        double fr = q == QM ? 1 : U, ex = q == QM || q < 0 ? 0 : 1 - U, exo = ex, nq = q < 0 ? 0 : q;
        s->loss[me] = 2;
        if (l <= 1) {
            for (int e = 0; e < nl; e++) if (L[e].hole == l) {
                add(s, me, off + SB(up, L[e].to), dl * fr * L[e].m * L[e].n);
                double x = L[e].old ? exo : ex * mn(nq, L[e].n);
                if (x > 0) add(s, me, off + SB(q, L[e].to), dl * x * L[e].m);
            }
            add(s, me, off + SB(up, l), dl * fr * d_);
            if (q >= 0) add(s, me, off + SB(q, l), dl * (ex * nq + exo));
        } else {
            add(s, me, off + SB(up, l), dl * fr * 2 * d_);
            add(s, me, off + SB(q, l), dl * (ex * nq + 2 * exo));
            double gr = l == U1 ? g0 : l == MID ? (k == 1 ? 2 * g0 : g0) : l == WW ? 2 * g0 : 0;
            add(s, me, me, gr);
            if (l == U1) add(s, me, off + SB(q, H1), dl / D);
            if (l == D1) add(s, me, off + SB(q, H1), dl * D);
            if (l == D2) add(s, me, off + SB(q, H2), dl * D);
            if (l == MID) { add(s, me, off + SB(q, H2), dl / D); add(s, me, off + SB(q, H1), k == 1 ? dl / D : dl * D); }
            if (l == WW) { add(s, me, off + SB(q, H1), dl * D); add(s, me, off + SB(q, H2), dl * D); }
        }
    }
}
/* visible ring at type k: rate and image; own = card's own link */
static int where(int k, int l, int own) {
    if (l == 0) return H1;
    if (l == 1) return H2;
    if (k == 0) return l == 3 ? MID : l == 4 ? D2 : WW;
    if (k == 1) return l == 2 ? MID : l == 3 ? (own ? D1 : MID) : D2;
    return l == 2 ? U1 : l == 3 ? D1 : own ? D2 : MID;
}
/* phase A in one cell; mode; tR = right end; feed: with the three phase-B systems behind it */
static int buildA(struct sys *s, int mode, double tR, int feed) {
    int Z = nA, nst = SA(nA + 1, 0); double vis = (1 - U) * (1 - exp(-D * dl * tR)), keep = 1 - vis;
    s->n = nst + (feed ? 3 * NB : 0); s->ne = 0; memset(s->loss, 0, sizeof s->loss);
    for (int c = 0; c <= nA; c++) for (int l = 0; l < 5; l++) {
        int me = SA(c, l), *n = NN[c], j = c < nA ? n[0] + n[1] + n[2] : 99;
        if (c == Z && mode == DOWN) continue;
        if (c < nA && l >= 2 && n[l - 2] == 0) continue;
        if (l == 0) { s->loss[me] += dl; add(s, me, SA(c, 1), dl / D); }
        if (l == 1) { s->loss[me] += dl; add(s, me, SA(c, 0), dl * D); }
        if (l == 2 && mode == UP) add(s, me, me, g0);
        if (l > 2 && mode == DOWN) s->loss[me] += (D - 1) * dl;
        for (int k = 0; k < 3; k++) {
            int at = l == sideof(k), own = l == k + 2; double ff = at ? phi[k] : 1, ret = exp(-(D * dl + (k == 0 ? g0 : 0)) * tR);
            if (c == Z) {
                if (at) add(s, me, SA(Z, k + 2), dl * cn[k] * phi[k]);
                if (own) add(s, me, SA(Z, sideof(k)), dl / phi[k]);
                if (feed) add(s, me, nst + k * NB + SB(QM, l < 2 ? l : WW), dl * cn[k] * ff);
                continue;
            }
            double f = cn[k] - n[k], u = n[k];
            if (f > 0) {
                s->loss[me] += dl * f;
                int t = j < JM ? idA[n[0] + (k == 0)][n[1] + (k == 1)][n[2] + (k == 2)] : Z;
                if (t != Z || mode == UP) add(s, me, SA(t, at ? k + 2 : l), dl * f * U * ff);
                if (feed) {
                    int q = k < 2 ? n[2] : n[0] + n[1]; if (q > QM) q = QM;
                    add(s, me, nst + k * NB + (j == 0 ? l : SB(q, where(k, l, 0))), dl * f * (1 - U) * ff);
                }
            }
            if (u > 0 && mode == UP) {
                if (at) { s->loss[me] += dl * u; add(s, me, SA(c, k + 2), dl * u * phi[k]); }
                if (own) add(s, me, SA(c, sideof(k)), dl / phi[k]);
                if (feed) {
                    add(s, me, nst + k * NB + SB(QM, where(k, l, 0)), dl * vis * ff * (own ? u - 1 : u));
                    if (own) add(s, me, nst + k * NB + SB(QM, where(k, l, 1)), dl * (1 - U) * (1 - ret));
                }
            }
            if (u > 0 && mode == DOWN) {
                s->loss[me] += dl * u;
                if (at) add(s, me, SA(c, k + 2), dl * keep * u * phi[k]);
                else if (own) { add(s, me, me, dl * keep * (u - 1)); add(s, me, SA(c, sideof(k)), dl * ret / phi[k]); }
                else add(s, me, me, dl * keep * u);
            }
        }
    }
    if (feed) for (int k = 0; k < 3; k++) buildB(s, nst + k * NB, k);
    return nst;
}
static void setup(int d, double u) {
    d_ = d; D = d - 1; U = u; dl = 1 / d_; g0 = (D - 1) / (d_ * D);
    Hw[0] = D; Hw[1] = 1 / D; Hw[2] = 1 / (D * D); phi[0] = D; phi[1] = 1 / D; phi[2] = 1 / D;
    cn[0] = 1; cn[1] = D - 1; cn[2] = D; listA();
}
/* signed sum with rounding down: v >= 0 mass between lo and up */
static double lowmul(double co, double lo, double up) {
    double e = CERT ? 1e-12 * (1 + fabs(co)) : 0;       /* error of exp, log and of the differences */
    return co > 0 ? co * lo - e * up : co * up - e * up;
}
/* certified lower bound for the gain; nc = number of cells */
static double gain(double tau, double l0, double k1, double k2, int nc) {
    static struct sys s, b; static double xU[2][MAXS], xL[2][MAXS], in[2][2][MAXS], y[2][2][3 * NB], yi[2][2][NB];
    double h = tau / nc, val = Al(l0) - Bl(l0) / D - (CERT ? 1e-13 * (1 + exp(fabs(l0))) : 0), cl[2][2][2];
    memset(xU, 0, sizeof xU); memset(xL, 0, sizeof xL);
    xU[0][0] = xL[0][0] = 1; xU[1][1] = wid(1 / D, UP); xL[1][1] = wid(1 / D, DOWN);
    for (int i = 0; i < nc; i++) {
        double tL = i * h, tR = (i + 1) * h, sm = (i + 0.5) * h, a = (1 + exp(-2 * sm * dl)) / 2; int nst = 0;
        for (int st = 0; st < 2; st++) {
            nst = buildA(&s, UP, tR, 1);
            for (int e = nst; e < s.n; e++) xU[st][e] = 0;
            flow(&s, h, xU[st], in[1][st], UP);
            memcpy(y[1][st], xU[st] + nst, sizeof(double) * 3 * NB);
            buildA(&s, DOWN, tR, 1);
            for (int e = nst; e < s.n; e++) xL[st][e] = 0;
            flow(&s, h, xL[st], in[0][st], DOWN);
            memcpy(y[0][st], xL[st] + nst, sizeof(double) * 3 * NB);
        }
        for (int k = 0; k < 3; k++) {
            double g1 = k == 2 ? 1 : Hw[k], g2 = k == 2 ? Hw[2] : 1 / D;
            double l1 = k1 * log((a * g1 + (1 - a) * g2) / ((1 - a) * g1 + a * g2)), M[2][2];
            /* masses at the first visible ring = everything that enters phase B; recomputed from the integrals of phase A */
            for (int m = 0; m < 2; m++) for (int st = 0; st < 2; st++) {
                double q = 0, vis = (1 - U) * (1 - exp(-D * dl * tR)), ret = exp(-(D * dl + (k == 0 ? g0 : 0)) * tR);
                for (int c = 0; c <= nA; c++) for (int l = 0; l < 5; l++) {
                    double I = in[m][st][SA(c, l)], ff = l == sideof(k) ? phi[k] : 1; int own = l == k + 2;
                    if (c == nA) { if (m) q += dl * cn[k] * ff * I; continue; }
                    q += dl * (cn[k] - NN[c][k]) * (1 - U) * ff * I;
                    if (m && NN[c][k]) q += dl * I * (own ? (NN[c][k] - 1) * vis + (1 - U) * (1 - ret) : vis * NN[c][k] * ff);
                }
                M[m][st] = CERT ? (m ? q * (1 + 1e-12) : q * (1 - 1e-12)) : q;
            }
            val += lowmul(Al(l1) - Al(l0), M[0][0], M[1][0]) + lowmul(-(Bl(l1) - Bl(l0)), M[0][1], M[1][1]);
            /* phase B */
            struct lk L[6]; int nl = links(k, L); double dA[6], dB[6]; int pos[6], neg[6];
            for (int e = 0; e < nl; e++) {
                double u1 = g1 * (L[e].hole == 0 ? L[e].m : 1), u2 = g2 * (L[e].hole == 1 ? L[e].m : 1);
                double l2 = k2 * log((a * u1 + (1 - a) * u2) / ((1 - a) * u1 + a * u2)) + (1 - k2) * l1;
                dA[e] = Al(l2) - Al(l1); dB[e] = Bl(l2) - Bl(l1); pos[e] = neg[e] = 1;
                for (int z = 0; z < 2; z++) { double aa = (1 + exp(-2 * (z ? tR : tL) * dl)) / 2;
                    double br = dA[e] * (aa * u1 + (1 - aa) * u2) - dB[e] * ((1 - aa) * u1 + aa * u2), eps = 1e-9 * (1 + fabs(dA[e]) + fabs(dB[e])) * (u1 + u2);
                    if (br <= eps) pos[e] = 0; if (br >= -eps) neg[e] = 0; }
            }
            for (int j = i; j < nc; j++) {
                double t = (j + 1 - i) * h, mu = 1 - exp(-(d_ - 2) * dl * t), still = 1 - U * mu;
                if (j > i) { b.n = NB; b.ne = 0; buildB(&b, 0, k); }
                for (int st = 0; st < 2; st++) for (int m = 0; m < 2; m++) {
                    if (j == i) memcpy(yi[m][st], in[m][st] + nst + k * NB, sizeof(double) * NB);
                    else flow(&b, h, y[m][st] + k * NB, yi[m][st], m);
                    cl[m][st][0] = yi[m][st][0]; cl[m][st][1] = yi[m][st][1];
                }
                for (int e = 0; e < nl; e++) {
                    double r = dl * L[e].n, N[2][2], w[2];            /* bracket > 0: least weight for all; < 0: largest; else each bound its own */
                    w[0] = L[e].old ? (neg[e] ? 1 : still) : 1 - U; w[1] = L[e].old ? (pos[e] ? still : 1) : 1 - U;
                    for (int m = 0; m < 2; m++) for (int st = 0; st < 2; st++)
                        N[m][st] = r * w[m] * (L[e].hole == 0 ? cl[m][st][0] * L[e].m + cl[m][st][1] : cl[m][st][0] + cl[m][st][1] * L[e].m) * (CERT ? (m ? 1 + 1e-12 : 1 - 1e-12) : 1);
                    val += lowmul(dA[e], N[0][0], N[1][0]) + lowmul(-dB[e], N[0][1], N[1][1]);
                    double pa = mx(0, -dA[e]), pb = mx(0, dB[e]);
                    for (int q = 0; q <= QM; q++) for (int st = 0; st < 2; st++) {
                        double *Y = yi[1][st] + SB(q, 0), S = 0; for (int l = 2; l < 7; l++) S += Y[l];
                        S += L[e].hole == 0 ? Y[0] * L[e].m + Y[1] : Y[0] + Y[1] * L[e].m;
                        val -= (st ? pb : pa) * r * (L[e].old || q == QM ? 1 : 1 - U) * S * (CERT ? 1 + 1e-12 : 1);
                    }
                }
            }
        }
    }
    return val / ((1 - 1 / D) * log(D)) - (CERT ? 1e-12 : 0);
}
