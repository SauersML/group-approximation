/* Independent check of the inequality behind "a red segment keeps a safe distance from blue" (third version, with room for the rounding of the machine).
 *
 * v = height above the red line, A = explored area, in units of the age.  For a function f >= 1, nondecreasing in v and A:
 *     g(y,B) = int_0^1 2 w^(1-beta) f(y w, B w^2) dw ,   Game(v,A) = best value of the opponent for one step (see game()),
 *     Tf(v,A) = max(1, inf over A' <= A of exp(A-A') Game(v,A'))   in the box v <= VM, A <= AM.
 * Wanted: such an f with Tf <= f in the box, f = fs outside, Game <= fs outside.
 *
 * What the table means.  u = ln y, s = ln(B/y^2).  H(i,j) belongs to the cell u_i < u <= u_(i+1), s_j <= s <= s_(j+1)  (j = 0: all s <= s_1).
 * Let f be the largest nondecreasing function on the box with f <= H on every cell and f <= fs (and f = 1 for v <= V0); f = fs outside.
 * (1) g <= G on the whole table, G bilinear in (u,s):
 *     along a line of constant s in [s_j, s_(j+1)] f is at most H(i,j), so g is at most the solution of G' = 2H - (2-beta)G with the data of column j.
 *     On one cell this solution is concave and increasing (then its tangent lies above it) or convex and decreasing (then its chord does):
 *     build() takes the larger of the two end values.  Between the columns j and j+1 the interpolation is at least column j
 *     IF G IS NONDECREASING IN s.  This needs H nondecreasing in j; mono() makes it so before every pass, and it is checked at the end.
 * (2) game() reads G only at the upper end in y and in B of what it has to cover.  There G >= g(upper end) >= g(point), because f is nondecreasing.
 *     So G itself need not be monotone in y at fixed B (it is not: it jumps where A crosses AM).
 * (3) Tf is nondecreasing, and on each cell at most its value at the upper corner, hence at most the new table Hn.
 *     If Hn <= H on every cell and Tf <= fs, then Tf is one of the functions of which f is the largest: Tf <= f.
 *
 * Room for the rounding of the machine (this is the only difference from the version without it):
 *     XUP  every point at which game() reads G is moved up by XUP cells in u and in s, so up in y and in B;
 *     GUP  every step of build() is multiplied by 1 + GUP, the start g0 by 1 + G0UP;
 *     WUP  every step of game() is multiplied by 1 + WUP;
 *     lim  the largest explored area reached in one step of game() is raised by the factor 1 + 1e-14;
 *     8    no corner of a cell may have an area within 1e-6 (relative) of AM, so that no cell is put on the wrong side.
 * Each of them is far larger than the error it has to cover; the bounds are in the proof page.
 */
#define XUP 1e-8
#define GUP 1e-12
#define G0UP 1e-9
#define WUP 1e-11
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

static double BETA = 1.005, ETA = 5e-4, DU = 0.04, DS = 0.08, D0 = 0.04, RHO = 0.03;
static double V0 = 0.05, VM = 16, AM = 22, MM = 34, SMIN = -11, K = 100, a_ = 4, b_ = 9, e_ = 1;
static int NT = 64, PASSES = 60, NTH = 8;
static int I, S, IB, J;                 /* table sizes; rows 0..IB-1 have upper end inside the box; M-nodes 0..J */
static double *G, *H, *Hn, *m, *lm, *ie;     /* G[(I+1)*(S+1)], H[I*(S+1)] */
static double LV0;
#define g_(i, j) G[(size_t)(i) * (S + 1) + (j)]
#define h_(i, j) H[(size_t)(i) * (S + 1) + (j)]
#define hn_(i, j) Hn[(size_t)(i) * (S + 1) + (j)]

static double fs(double v, double A) { double q = A / a_; q *= q; return 1 + K * v * v * (1 + b_ / (v * v + e_)) * (1 + q * q); }
static double p2(double e) { return 2 / (e - BETA); }          /* int_0^1 2 w^(e-1-beta) dw */
/* moments: E (B+xi)^4 for xi exponential */
static double e4(double B) { return B * B * B * B + 4 * B * B * B + 12 * B * B + 24 * B + 24; }

/* exact G at u = ln V0: f = 1 where A <= AM, f = fs where A > AM (v <= V0) */
static double g0(double B) {
    double w0 = B > AM ? sqrt(AM / B) : 1, y2 = V0 * V0, q = pow(B / a_, 4);
    if (B <= AM) return p2(2);
#define T_(e) (p2(e) * (1 - pow(w0, (e) - BETA)))
    return p2(2) + K * (1 + b_ / e_) * y2 * (T_(4) + q * T_(12));
}
static double endval(double g, double h) {   /* upper bound for G at the end of a cell, see (1) */
    double k = 2 - BETA, c = exp(-k * DU);
    return fmax(g + 2 * DU * (h - (1 - BETA / 2) * g), c * g + (1 - c) * 2 / k * h);
}
static void mono(void) { for (int i = 0; i < I; i++) for (int j = 1; j <= S; j++) if (h_(i, j) < h_(i, j - 1)) h_(i, j) = h_(i, j - 1); }
static void build(void) {
    for (int j = 0; j <= S; j++) {
        g_(0, j) = g0(V0 * V0 * exp(SMIN + (j + 1) * DS)) * (1 + G0UP);   /* one node up: safe between the nodes */
        for (int i = 0; i < I; i++) g_(i + 1, j) = endval(g_(i, j), h_(i, j)) * (1 + GUP);
    }
}
/* W(M_j, 0) for one v, all j.   New solver (the old one was a valid bound but did not converge).
   J(M,R) is nondecreasing in M: the same free arcs can be played with more blocked area left, and g grows with M.
   One step R0 -> R1 = R0 + h, free area X in [0,h] gained in it, Phi(c) = int_0^c g dt (concave, Phi(0) = 0).
   With p(s) = exp(-free area so far) <= 1, P = int p <= h, u = int p c = 1 - exp(-X), Jensen gives
       gain = int p Phi(c) ds <= P Phi(u/P) <= h Phi(u/h).
   So J(M,R0) <= max over X of  h Phi((1-exp(-X))/h) + exp(-X) J(M+X, R1),  M + X >= R1,
   The step is cut into NS pieces in R; then Phi(c) is the largest mean of g over a subset of measure c of
   (angle) x (place in the step): sort the NT*NS upper values (bathtub principle; the density p*1 is at most 1).
   For X between two nodes the first term is taken at the upper end, exp(-X) at the lower end, J at the upper node. */
static double HM = 0.08, DR = 0.012; static int NRW = 8;
static int down(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x < y) - (x > y); }
static void game(double v, double *W0) {
    double Rv = M_PI * v * v * (1 + 1e-12), Rt = fmin(Rv, MM), up = (1 + ETA) * v, ymax = (2 + ETA) * v, B4 = e4(MM) / pow(a_, 4), kap = 1.25;
    double D = kap * (p2(2) + K * (ymax * ymax * (p2(4) + p2(12) * B4) + b_ * (p2(2) + p2(10) * B4)));
    double *Wn = malloc(8 * (J + 1)), *Wc = malloc(8 * (J + 1)), *ex = malloc(8 * (J + 1)), *en = malloc(8 * (J + 1)), *ph = malloc(8 * (16 * NT + 2));
    double *R = malloc(8 * 100000); int nr = 0; R[0] = 0;
    while (R[nr] < Rt) { double h = fmin(HM, Rt / NRW); R[nr + 1] = R[nr] + h > Rt - 0.3 * h ? Rt : R[nr] + h; nr++; }
    for (int j = 0; j <= J; j++) { ex[j] = exp(m[j]); en[j] = exp(-m[j]); Wn[j] = Rv > MM ? D : 0; }
    Wn[J] = D;
    for (int k = nr - 1; k >= 0; k--) {
        double R0 = R[k], R1 = R[k + 1], h = R1 - R0, eh = exp(-h), top = -1;
        int NS = (int)ceil((sqrt(R1 / M_PI) - sqrt(R0 / M_PI)) / DR); if (NS > 16) NS = 16; if (NS < 1) NS = 1; int NN = NT * NS;
        int j0 = 0; while (j0 < J && m[j0] < R0) j0++;
        int nl = j0;                                        /* first node >= max(R1, m[j]) */
        Wc[J] = D;
        for (int j = j0; j < J; j++) {
            if (m[j] + h > top && top < MM) {                           /* table of Phi for the next group of nodes, g at the largest M */
                top = fmin(MM, m[j] + h + fmax(0.01, 0.012 * m[j])); ph[0] = 0;
                for (int s = 0; s < NS; s++) for (int q = 0; q < NT; q++) {
                    double r0 = sqrt((R0 + h * s / NS) / M_PI), r1 = sqrt((R0 + h * (s + 1) / NS) / M_PI) * (1 + 1e-14), c = cos(M_PI * q / NT), y = up + (c > 0 ? r1 : r0) * c; if (y < V0) y = V0;
                    double ly = log(y), x = (ly - LV0) / DU + XUP, z = (log(top) - 2 * ly - SMIN) / DS + XUP; int i = (int)x, n;
                    if (i > I - 1) { fprintf(stderr, "table too short\n"); exit(1); }
                    x -= i; if (x < 0) x = 0; if (z < 0) z = 0; n = (int)z; if (n > S - 1) { fprintf(stderr, "s table too short\n"); exit(1); } z -= n;
                    double A = g_(i, n) + z * (g_(i, n + 1) - g_(i, n)), B = g_(i + 1, n) + z * (g_(i + 1, n + 1) - g_(i + 1, n));
                    ph[s * NT + q + 1] = A + x * (B - A);
                }
                if (NS > 1) qsort(ph + 1, NN, 8, down);
                for (int q = 1; q <= NN; q++) ph[q] = ph[q - 1] + ph[q] / NN;
                ph[NN + 1] = ph[NN];
            }
            if (nl < j) nl = j; while (nl < J && m[nl] < R1) nl++;
            double best = 0, e = ex[j], f = NN / h, lim = (m[j] + h) * (1 + 1e-14); int n = nl;
            if (n == j) { best = Wn[j]; n++; }
            for (; n <= J && m[n - 1] < lim; n++) {
                double lo = e * en[n - 1]; if (m[n - 1] < R1) lo = m[j] < R1 ? exp(m[j] - R1) : lo; if (lo > 1) lo = 1;
                double hi = e * en[n]; if (hi < eh) hi = eh;
                double p = (1 - hi) * f; int l = (int)p; if (l > NN) { l = NN; p = NN; }
                double x = h * (ph[l] + (p - l) * (ph[l + 1] - ph[l])) + lo * Wn[n];
                if (x > best) best = x;
            }
            Wc[j] = best * (1 + WUP);
        }
        double *t = Wn; Wn = Wc; Wc = t;
    }
    memcpy(W0, Wn, sizeof(double) * (J + 1));
    free(Wn); free(Wc); free(ex); free(en); free(ph); free(R);
}
static double C(const double *W0, double A) {       /* min over A' <= A, A' = A or a node */
    int j = 0; double best = 1e300;
    while (j < J && m[j + 1] <= A) { best = fmin(best, exp(A - m[j]) * W0[j]); j++; }
    best = fmin(best, exp(A - m[j]) * W0[j]);
    if (j < J) best = fmin(best, W0[j + 1]);   /* A' = A, rounded up to the next node */
    return best;
}
static int nexti; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static double base_c, *CB;
static void *work(void *x) {
    (void)x; double *W0 = malloc(sizeof(double) * (J + 1));
    for (;;) {
        pthread_mutex_lock(&mu); int i = nexti--; pthread_mutex_unlock(&mu);
        if (i < -1) break;
        double v = V0 * exp((i + 1) * DU);
        game(v, W0);
        if (i < 0) { base_c = C(W0, AM); continue; }
        CB[i] = C(W0, AM) / fs(v, AM);
        for (int j = 0; j <= S; j++) {
            double A = v * v * exp(SMIN + (j + 1) * DS);
            hn_(i, j) = A > AM ? fs(v, A) : fmax(1, C(W0, A));
        }
    }
    free(W0); return 0;
}
static void pass(void) {
    pthread_t t[64]; nexti = IB - 1;
    for (int k = 0; k < NTH; k++) pthread_create(t + k, 0, work, 0);
    for (int k = 0; k < NTH; k++) pthread_join(t[k], 0);
}
static double outside(void) {
    /* v >= VM: y <= rho v with rho = 1+eta+min(1, sqrt((A+xi)/pi)/VM); A >= AM: y <= (2+eta) v */
    double w1 = 0, x4 = pow(a_, 4), c2 = p2(4), c12 = p2(12), c0 = p2(2), c10 = p2(10), step = 1.005, dx = 0.01;
    for (double A0 = 0; A0 < 1e5; A0 = A0 < 1 ? A0 + 0.005 : A0 * step) {
        double A = A0 < 1 ? A0 + 0.005 : A0 * step, n1 = 0;               /* numerator at the upper end, h(A) at the lower end */
        for (double x = 0; x < 60; x += dx) {
            double B = A + x + dx, rho = 1 + ETA + fmin(1, sqrt(B / M_PI) / VM);
            n1 += (exp(-x) - exp(-x - dx)) * (rho * rho * (c2 + c12 * B * B * B * B / x4) + b_ / (VM * VM) * (c0 + c10 * B * B * B * B / x4));
        }
        w1 = fmax(w1, n1 / (1 + pow(A0 / a_, 4)));
    }
    double h = 1 + pow(AM / a_, 4), y2 = (2 + ETA) * (2 + ETA), w2 = fmax(y2 * (c2 + c12 * e4(AM) / x4), (y2 * c12 + c10 * pow(2, BETA - 10)) * e4(AM) / x4 + c0 * y2) / h;
    double o[5] = {w1 + c0 / (K * VM * VM), (y2 * c12 + b_ / (VM * VM) * c10) * 1.001 + c0 / (K * VM * VM), w2 + c0 / (K * 0.1225 * h), w2, c0 * (1 - exp(-M_PI * 0.1225))}, x = 0;
    printf("outside, each must be < 1:  v>=VM %.4f (A>1e5: %.4f)  A>=AM, v>=0.35 %.4f  v<0.35 %.4f and %.4f\n", o[0], o[1], o[2], o[3], o[4]);
    int bad = 0; for (int i = 0; i < 5; i++) { if (!(o[i] < 1)) bad = 1; x = fmax(x, o[i]); }
    return bad ? fmax(x, 1) : x;
}
#include <unistd.h>
int main(int ac, char **av) {
    if (getenv("ALARM")) alarm(atoi(getenv("ALARM")));
    const char *in = 0, *out = 0; double INF = 1e-3, ACC = 10;
    for (int i = 1; i + 1 < ac; i += 2) {
        const char *k = av[i]; double x = atof(av[i + 1]);
#define P(n, var) if (!strcmp(k, n)) var = x;
        P("beta", BETA) P("eta", ETA) P("du", DU) P("ds", DS) P("d0", D0) P("rho", RHO) P("v0", V0) P("vm", VM) P("am", AM)
        P("mm", MM) P("smin", SMIN) P("K", K) P("a", a_) P("b", b_) P("e", e_) P("nt", NT) P("passes", PASSES) P("threads", NTH) P("infl", INF) P("acc", ACC) P("hm", HM) P("dr", DR) P("rows", NRW)
        if (!strcmp(k, "in")) in = av[i + 1];
        if (!strcmp(k, "out")) out = av[i + 1];
    }
    LV0 = log(V0); IB = (int)floor((log(VM) - LV0) / DU + 1e-9); VM = V0 * exp(IB * DU);
    I = IB + (int)ceil(log(2.02) / DU) + 1; S = (int)ceil((log(MM) - 2 * LV0 - SMIN) / DS) + 1;
    J = 0; for (double x = 0; x < MM; x += fmax(D0, RHO * x)) J++;
    m = malloc(8 * (J + 2)); lm = malloc(8 * (J + 2)); m[0] = 0; for (int j = 1; j <= J; j++) m[j] = m[j - 1] + fmax(D0, RHO * m[j - 1]);
    m[J] = MM; if (m[J] - m[J - 1] < 1e-3) { J--; m[J] = MM; }
    for (int j = 0; j <= J; j++) lm[j] = log(m[j] * (1 + 1e-13));
    ie = malloc(8 * (J + 1)); for (int j = 0; j < J; j++) ie[j] = 1 / expm1(m[j + 1] - m[j]);
    G = calloc((size_t)(I + 1) * (S + 1), 8); H = calloc((size_t)I * (S + 1), 8); Hn = calloc((size_t)I * (S + 1), 8); CB = calloc(I, 8);
    printf("beta %g eta %g du %g ds %g M-nodes %d nt %d  table %d x %d  rows in box %d  VM %.4f AM %g MM %g\n", BETA, ETA, DU, DS, J + 1, NT, I + 1, S + 1, IB, VM, AM, MM);
    double out_ = outside(), room = exp(10 * DU + 4 * DS);   /* room: growth of fs inside one cell */
    for (int i = 0; i < I; i++) for (int j = 0; j <= S; j++) {
        double v = V0 * exp((i + 1) * DU), A = v * v * exp(SMIN + (j + 1) * DS);
        h_(i, j) = i >= IB || A > AM ? fs(v, A) : 1;
    }
    if (in) {   /* start from a coarser table */
        FILE *f = fopen(in, "r"); int i1, s1; double d1, d2, v1, sm;
        if (!f || fscanf(f, "%d %d %lf %lf %lf %lf", &i1, &s1, &d1, &d2, &v1, &sm) != 6) { puts("bad table"); return 1; }
        double *T = malloc(sizeof(double) * i1 * (s1 + 1)); for (int k = 0; k < i1 * (s1 + 1); k++) if (fscanf(f, "%lf", T + k) != 1) { puts("bad table"); return 1; }
        fclose(f);
        int same = i1 == IB && s1 == S && d1 == DU && d2 == DS && v1 == V0 && sm == SMIN; printf("start table read, %s\n", same ? "same grid, taken as it is" : "other grid, interpolated");
        for (int i = 0; i < IB; i++) for (int j = 0; j <= S; j++) {
            if (same) { double v = V0 * exp((i + 1) * DU); if (v * v * exp(SMIN + (j + 1) * DS) <= AM) h_(i, j) = fmax(1, T[(size_t)i * (S + 1) + j]); continue; }
            double v = V0 * exp((i + 1) * DU), s = SMIN + (j + 1) * DS; if (v * v * exp(s) > AM) continue;
            double x = log(v / v1) / d1 - 1, y = (s - sm) / d2 - 1; int p = (int)floor(x), q = (int)floor(y); x -= p; y -= q;
            if (p < 0) { p = 0; x = 0; } if (p > i1 - 2) { p = i1 - 2; x = 1; } if (q < 0) { q = 0; y = 0; } if (q > s1 - 1) { q = s1 - 1; y = 1; }
            double *t = T + (size_t)p * (s1 + 1) + q; double z = (1 - x) * ((1 - y) * t[0] + y * t[1]) + x * ((1 - y) * t[s1 + 1] + y * t[s1 + 2]);
            h_(i, j) = fmax(1, fmin(z, fs(v, v * v * exp(s))));
        }
        free(T);
    }
    if (getenv("DBG")) { double *W0 = malloc(8 * (J + 1)); build(); for (double v = atof(getenv("DBG")); v < 15; v *= 100) { game(v, W0); printf("v %.3f free %.4f:", v, p2(2) * (1 - exp(-M_PI * v * v))); for (int j = 0; j <= J; j += 6) printf(" %.3g:%.4g", m[j], W0[j]); puts(""); } return 0; }
    int ok = 0; double last = 0, w_ = 1e300;
    for (int n = 1; n <= PASSES && !ok; n++) {
        mono(); build(); pass();
        double add = 0, d = 0, lam, wv = 0, wA = 0, up = 0, dn = 1e300, tot = 0, w = 0, ti = 0;
        for (int i = 0; i < IB; i++) for (int j = 0; j <= S; j++) {
            double v = V0 * exp((i + 1) * DU), A = v * v * exp(SMIN + (j + 1) * DS), r = hn_(i, j) / h_(i, j);
            if (A > AM) { hn_(i, j) = h_(i, j); continue; }
            if (r > up) up = r; if (r < dn) dn = r;
            double x = hn_(i, j) / fs(v, A); if (x > w) { w = x; wv = v; wA = A; } tot += log(hn_(i, j)); ti++; d += (hn_(i, j) - h_(i, j)) / fs(v, A);
        }
        double fmid; { int i = (int)((log(2.) - LV0) / DU) - 1, j = (int)((log(.05) - 2 * log(2.) - SMIN) / DS) - 1; fmid = hn_(i, j); }
        for (int i = 0; i < IB; i++) if (CB[i] > w) { w = CB[i]; wv = V0 * exp((i + 1) * DU); wA = AM; }
        ok = up <= 1 - 1e-6 && base_c < 1 && w * room < 1;
        printf("pass %d  max new/old %.9f  min %.6f  mean log f %.5f  f(2,0.05) %.4f  max f/fs %.4f at (%.3g,%.3g)  C(V0,AM) %.4f\n", n, up, dn, tot / ti, fmid, w, wv, wA, base_c);
        w_ = w; fflush(stdout);
        if (ok || n == PASSES) break;
        /* next trial: never below the old one; every 6th pass a longer step along the last change */
        lam = last > 0 && d > 0 ? d / last : 0; last = d;
        if (n % 6 == 0 && lam > 0.3 && lam < 0.997) { add = fmin(ACC, 1.3 * lam / (1 - lam)); last = 0; }
        printf("        ratio of successive changes %.4f  step %.2f\n", lam, add); fflush(stdout);
        for (int i = 0; i < IB; i++) for (int j = 0; j <= S; j++) {
            double v = V0 * exp((i + 1) * DU), A = v * v * exp(SMIN + (j + 1) * DS); if (A > AM) continue;
            double x = hn_(i, j) * (1 + INF) + add * fmax(0, hn_(i, j) - h_(i, j));
            h_(i, j) = fmax(h_(i, j), fmin(x, fs(v, A)));
        }
    }
    /* H, G and Hn are those of the last pass.  Every condition is looked at again; the verdict depends on all of them. */
    double q1 = 0, q2 = 1e300, q3 = 1e300, q4 = 1e300, q8 = 1e300; long n1 = 0, n2 = 0, n3 = 0, n4 = 0, n5 = 0;   /* counted with !(...), so that NaN counts as a failure */
    for (int i = 0; i < IB; i++) if (!(CB[i] * room < 1)) n5++;
    for (int i = 0; i < I; i++) for (int j = 0; j <= S; j++) {
        double v = V0 * exp((i + 1) * DU), A = v * v * exp(SMIN + (j + 1) * DS), x;
        q8 = fmin(q8, fabs(A / AM - 1));
        if (i < IB && A <= AM) { x = hn_(i, j) / h_(i, j); if (!(x <= 1 - 1e-6)) n1++; q1 = fmax(q1, x); if (!(hn_(i, j) * room < fs(v, A))) n5++; }
        else if (!(h_(i, j) >= fs(v, A) * (1 - 1e-14))) n1++;                    /* outside the box H has to be fs */
        x = g_(i + 1, j) / endval(g_(i, j), h_(i, j)) - 1; q3 = fmin(q3, x); if (!(x >= 0)) n3++;
        if (j < S) { x = h_(i, j + 1) / h_(i, j) - 1; q4 = fmin(q4, x); if (!(x >= 0)) n4++; }
    }
    for (int i = 0; i <= I; i++) for (int j = 0; j < S; j++) { double x = g_(i, j + 1) / g_(i, j) - 1; q2 = fmin(q2, x); if (!(x >= -1e-13)) n2++; }
#define Y(c) ((c) ? "yes" : "NO")
    int c1 = n1 == 0, c2 = base_c < 1, c3 = n5 == 0 && w_ * room < 1, c4 = n4 == 0, c5 = n2 == 0, c6 = n3 == 0, c7 = out_ < 1, c8 = q8 > 1e-6;
    printf("1 new table <= (1 - 1e-6) old table in the box, fs outside: %s (%.9f, failing %ld)\n2 value at (V0,AM) < 1: %s (%.4f)\n3 new values below fs, with the growth inside a cell: %s (%.4f)\n", Y(c1), q1, n1, Y(c2), base_c, Y(c3), w_ * room);
    printf("4 H nondecreasing in s: %s (smallest step %.2e, failing %ld)\n5 G nondecreasing in s, everywhere game() can read: %s (smallest step %.2e, failing %ld)\n6 G above tangent and exact solution in every cell: %s (%.1e, failing %ld)\n7 outside numbers < 1: %s (%.4f)\n8 no corner close to AM: %s (nearest, relative: %.2e)\n", Y(c4), q4, n4, Y(c5), q2, n2, Y(c6), q3, n3, Y(c7), out_, Y(c8), q8);
    ok = c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8;
    printf("VERDICT: %s\n", ok ? "YES, all eight conditions hold: the inequality is shown for this beta and eta" : "NO, the inequality is not shown by this run");
    if (out) {
        FILE *f = fopen(out, "w"); fprintf(f, "%d %d %.17g %.17g %.17g %.17g\n", IB, S, DU, DS, V0, SMIN);
        for (int k = 0; k < IB * (S + 1); k++) fprintf(f, "%.17g\n", H[k]);
        fclose(f);
    }
    return !ok;
}
