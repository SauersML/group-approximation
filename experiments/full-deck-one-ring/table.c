/* What the last cards of a full deck lack (theta) against what the energy pays (C), for the degrees 5 to 64.
   Interval arithmetic: every number is a pair (lower bound, upper bound). Sums, products, quotients and roots are widened by
   more than one unit in the last place, library functions (exp, log, sinh, cosh) by 16 units.
   Formulas: one-visible-ring-bounds-how-fast-a-blocked-card-spreads (J) and
   a-random-greedy-set-bounds-the-energy-of-a-full-deck (C). The three conditions, C0 > theta0, f(0) > 0 and f(u_e) > 0, are in
   a-full-deck-mixes-abruptly-on-ramanujan-graphs-proof, section 3.
   cc -O2 -ffp-contract=off -o table table.c -lm ; ./table [first degree] [last degree] */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct { double l, h; } iv;
static double dn(double x) { return x - fabs(x) * 4.5e-16 - 1e-300; }
static double up(double x) { return x + fabs(x) * 4.5e-16 + 1e-300; }
static double dnf(double x) { return x - fabs(x) * 4e-15 - 1e-300; }
static double upf(double x) { return x + fabs(x) * 4e-15 + 1e-300; }
static iv I(double x) { iv r = {x, x}; return r; }
static iv dec(double x) { iv r = {dn(x), up(x)}; return r; }               /* a decimal number, read by the compiler */
static iv add(iv a, iv b) { iv r = {dn(a.l + b.l), up(a.h + b.h)}; return r; }
static iv sub(iv a, iv b) { iv r = {dn(a.l - b.h), up(a.h - b.l)}; return r; }
static iv mul(iv a, iv b) {
  double p = a.l * b.l, q = a.l * b.h, s = a.h * b.l, t = a.h * b.h;
  iv r = {dn(fmin(fmin(p, q), fmin(s, t))), up(fmax(fmax(p, q), fmax(s, t)))};
  return r;
}
static iv inv(iv a) {
  if (a.l <= 0) { puts("division by an interval that is not positive"); exit(1); }
  iv r = {dn(1 / a.h), up(1 / a.l)};
  return r;
}
static iv dvd(iv a, iv b) { return mul(a, inv(b)); }
static iv Exp(iv a) { iv r = {fmax(0, dnf(exp(a.l))), upf(exp(a.h))}; return r; }
static iv Log(iv a) { iv r = {dnf(log(a.l)), upf(log(a.h))}; return r; }
static iv Sqrt(iv a) { iv r = {dn(sqrt(a.l)), up(sqrt(a.h))}; return r; }
static iv Cosh(iv a) { iv r = {dnf(cosh(a.l)), upf(cosh(a.h))}; return r; } /* a >= 0 */
static iv Sinh(iv a) { iv r = {dnf(sinh(a.l)), upf(sinh(a.h))}; return r; } /* a >= 0 */
static iv pos(iv a) { iv r = {fmax(0, a.l), fmax(0, a.h)}; return r; }
static iv half(iv a) { return mul(a, I(.5)); }
static iv ipow(iv a, int n) { iv r = I(1); while (n-- > 0) r = mul(r, a); return r; }
static iv lo(iv a) { return I(a.l); }
static iv hi(iv a) { return I(a.h); }

/* ---- the bound J(u) from one visible ring ---- */
typedef struct { iv lam, z, er, g, c, om, B, a, E0, E1, Ep, Epp, R, Rp, Op, Oc; } pt;
static iv F(iv k, iv s) { return dvd(sub(I(1), Exp(sub(I(0), mul(k, s)))), k); }     /* integral of e^{-kt} over [0,s] */

static pt at(int d, iv u, double sd) {
  pt p;
  iv D = I(d - 1), r = inv(I(d)), q = sub(I(1), u), s = I(sd), rs = mul(r, s), O = I(0);
  iv uDr = mul(mul(u, D), r), k = add(uDr, r), ks = mul(k, s), e = Exp(sub(O, ks)), n = mul(r, Sqrt(D)), ns = mul(n, s);
  p.lam = Exp(sub(O, mul(uDr, s)));
  p.z = Exp(sub(O, mul(I(2), rs)));
  p.er = Exp(sub(O, rs));
  p.g = Exp(sub(O, mul(u, rs)));
  p.c = Exp(mul(q, rs));
  p.om = mul(mul(q, r), Exp(sub(O, mul(mul(I(2 * (d - 1)), q), rs))));
  p.B = ipow(mul(add(u, mul(q, p.er)), p.c), 2 * (d - 1));
  p.a = half(mul(p.lam, add(I(1), p.z)));
  iv f1 = F(uDr, s), f2 = F(add(uDr, mul(I(2), r)), s), Ia = half(add(f1, f2)), Ib = pos(half(sub(f1, f2)));
  p.E0 = F(k, s);
  p.E1 = dvd(sub(I(1), mul(e, add(I(1), ks))), mul(k, k));
  iv E2 = dvd(sub(I(2), mul(e, add(add(I(2), mul(I(2), ks)), mul(ks, ks)))), ipow(k, 3));
  p.Ep = mul(r, sub(mul(s, p.E0), p.E1));
  p.Epp = mul(r, sub(mul(s, p.E1), E2));
  iv uc = mul(u, p.c), ch = Cosh(ns);
  p.R = pos(mul(uc, sub(ch, I(1))));
  p.Rp = pos(mul(mul(uc, r), sub(mul(s, ch), dvd(Sinh(ns), n))));
  iv Y = mul(r, add(D, dvd(I(d - 2), D))), Yp = dvd(r, D), sR = dvd(mul(s, p.R), I(3)), sRp = mul(mul(s, p.Rp), I(.25));
  p.Op = add(mul(uc, add(mul(Y, Ia), mul(Yp, Ib))), add(mul(Y, sR), mul(Yp, sRp)));
  p.Oc = add(mul(uc, add(mul(Yp, Ia), mul(Y, Ib))), add(mul(Yp, sR), mul(Y, sRp)));
  return p;
}

/* (x-y) log(x/y) - (log D+1-1/D) x + (log D-1+D) y */
static iv G(int d, iv L, double x, double y) {
  iv X = I(x), Y = I(y), D = I(d - 1);
  return pos(add(sub(mul(sub(X, Y), Log(dvd(X, Y))), mul(sub(add(L, I(1)), inv(D)), X)), mul(add(sub(L, I(1)), D), Y)));
}

/* The bounds x1, x2, y3 grow with the numbers named first and fall with the others; y1, y2, x3 grow with all of theirs. */
static iv X1(int d, iv ur, iv lam, iv er, iv g, iv am, iv b, iv E0, iv Ep) {
  iv D = I(d - 1), e = mul(mul(mul(ur, g), I(d - 2)), pos(sub(dvd(E0, D), Ep)));
  return add(add(mul(D, add(mul(lam, er), mul(g, am))), dvd(mul(g, b), D)), e);
}
static iv X2(int d, iv ur, iv g, iv a, iv b, iv E0, iv Ep) {
  iv D = I(d - 1), e = mul(mul(mul(ur, g), I(d - 2)), pos(sub(dvd(E0, D), Ep)));
  return add(add(mul(g, add(a, dvd(b, mul(D, D)))), mul(mul(ur, g), pos(sub(mul(D, E0), Ep)))), e);
}
static iv Y3(int d, iv ur, iv g, iv lam, iv E0, iv Ep, iv E1, iv Epp) {
  iv D = I(d - 1);
  return add(add(dvd(mul(g, lam), D), mul(mul(ur, g), pos(sub(dvd(E0, D), Ep)))),
             mul(mul(dvd(ur, I(d)), mul(g, g)), pos(sub(mul(D, E1), Epp))));
}
static iv Y1(int d, iv B, iv b, iv Rp, iv a, iv R, iv Oc) {
  iv D = I(d - 1);
  return mul(B, add(add(mul(D, add(b, Rp)), dvd(add(a, R), D)), Oc));
}
static iv Y2(int d, iv B, iv b, iv Rp, iv a, iv R, iv Oc) {
  iv D = I(d - 1);
  return mul(B, add(add(add(b, Rp), dvd(add(a, R), mul(D, D))), Oc));
}
static iv X3(int d, iv B, iv lam, iv R, iv Rp, iv Op) { return mul(B, add(dvd(add(add(lam, R), Rp), I(d - 1)), Op)); }

/* Lower and upper bound for J. On a cell [s0,s1] every function of the time s is replaced by its value at one of the two ends.
   Falling: lam, z, er, g, om, a. Growing: c, B, E0, E1, Ep, Epp, R, Rp, Op, Oc. b = lam (1-z)/2 and a-lam er = lam (1-er)^2/2. */
static iv J(int d, double ud, int n) {
  iv u = I(ud), D = I(d - 1), r = inv(I(d)), L = Log(D), first = mul(sub(I(1), inv(D)), L), low = first, high = first, ur = mul(u, r);
  pt p = at(d, u, 0), q;
  double s0 = 0;
  for (int i = 1; i <= n; i++, p = q) {
    double x = (double)i / n, s1 = 3 * x * x;
    q = at(d, u, s1);
    iv ds = pos(sub(I(s1), I(s0))), o0 = pos(sub(I(1), hi(p.er))), o1 = sub(I(1), lo(q.er));
    iv bl = half(mul(lo(q.lam), pos(sub(I(1), hi(p.z))))), bh = half(mul(hi(p.lam), sub(I(1), lo(q.z))));
    iv al = half(mul(lo(q.lam), mul(o0, o0))), ah = half(mul(hi(p.lam), mul(o1, o1)));
    double x1 = X1(d, ur, lo(q.lam), lo(q.er), lo(q.g), al, bl, lo(p.E0), hi(q.Ep)).l;
    double x2 = X2(d, ur, lo(q.g), lo(q.a), bl, lo(p.E0), hi(q.Ep)).l;
    double y3 = Y3(d, ur, lo(q.g), lo(q.lam), lo(p.E0), hi(q.Ep), lo(p.E1), hi(q.Epp)).l;
    double y1 = Y1(d, hi(q.B), bh, hi(q.Rp), hi(p.a), hi(q.R), hi(q.Oc)).h;
    double y2 = Y2(d, hi(q.B), bh, hi(q.Rp), hi(p.a), hi(q.R), hi(q.Oc)).h;
    double x3 = X3(d, hi(q.B), hi(p.lam), hi(q.R), hi(q.Rp), hi(q.Op)).h;
    double g1 = x1 >= up((d - 1) * y1) ? G(d, L, x1, y1).l : 0, g2 = x2 >= up((d - 1) * y2) ? G(d, L, x2, y2).l : 0;
    double g3 = x3 <= dn((d - 1) * y3) ? G(d, L, x3, y3).l : 0;
    low = add(low, mul(mul(ds, lo(q.om)), add(add(I(g1), mul(D, I(g2))), mul(I(d - 2), I(g3)))));
    x1 = X1(d, ur, hi(p.lam), hi(p.er), hi(p.g), ah, bh, hi(q.E0), lo(p.Ep)).h;
    x2 = X2(d, ur, hi(p.g), hi(p.a), bh, hi(q.E0), lo(p.Ep)).h;
    y3 = Y3(d, ur, hi(p.g), hi(p.lam), hi(q.E0), lo(p.Ep), hi(q.E1), lo(p.Epp)).h;
    y1 = Y1(d, lo(p.B), bl, lo(p.Rp), lo(q.a), lo(p.R), lo(p.Oc)).l;
    y2 = Y2(d, lo(p.B), bl, lo(p.Rp), lo(q.a), lo(p.R), lo(p.Oc)).l;
    x3 = X3(d, lo(p.B), lo(q.lam), lo(p.R), lo(p.Rp), lo(p.Op)).l;
    g1 = x1 >= dn((d - 1) * y1) ? G(d, L, x1, y1).h : 0, g2 = x2 >= dn((d - 1) * y2) ? G(d, L, x2, y2).h : 0;
    g3 = x3 <= up((d - 1) * y3) ? G(d, L, x3, y3).h : 0;
    high = add(high, mul(mul(ds, hi(p.om)), add(add(I(g1), mul(D, I(g2))), mul(I(d - 2), I(g3)))));
    s0 = s1;
  }
  iv res = {low.l, high.h};
  return res;
}

/* ---- the energy: C(v) = C0 (1-v)/(1+zeta v) ---- */
#define FAR 600                                                            /* partners at distance 2 that are counted one by one */
typedef struct { iv C0, zeta; } en;

static en energy(int d, double td, double xd) {
  static iv cb[66][66], pw[66][FAR + 1], W[66][FAR + 1];
  int D = d - 1;
  iv O = I(0), l2 = sub(I(1), dvd(mul(I(2), Sqrt(I(D))), I(d))), t = dec(td), x = dec(xd), lg = dvd(Log(I(D)), I(D - 1));
  iv y = Exp(sub(O, lg)), G1 = sub(I(1), y), rho = half(sub(I(1), Exp(sub(O, mul(I(2), lg))))), k0 = dvd(mul(t, t), mul(I(2), l2));
  if (!(k0.h < 1 && 2 * td < 2 + l2.l)) { puts("parameters not allowed"); exit(1); }
  for (int n = 0; n <= d; n++) for (int k = 0; k <= n; k++) cb[n][k] = k == 0 || k == n ? I(1) : add(cb[n - 1][k - 1], cb[n - 1][k]);

  /* In[k] = integral over [0,1] of G1^k-(G1-G(t))^k dt = G1^k - A(k,D), where A(k,p) = integral over [y,1] of (s-y)^k s^{-p} ds.
     By parts A(k,p) = (k A(k-1,p-1) - G1^k)/(p-1). And 0 <= In[k] <= G1^k. */
  iv In[66], q[66], h[66], qs = O;
  In[0] = O;
  for (int k = 1; k <= d; k++) {
    int j = k < D ? 0 : k - D + 1, p = k < D ? D - k : 1;
    iv A = j == 2 ? add(sub(half(sub(I(1), mul(y, y))), mul(mul(I(2), y), G1)), mul(mul(y, y), lg)) : j == 1 ? sub(G1, mul(y, lg))
         : p == 1 ? lg : dvd(sub(Exp(mul(I(p - 1), lg)), I(1)), I(p - 1));
    while (j < k) { j++; p++; A = dvd(sub(mul(I(j), A), ipow(G1, j)), I(p - 1)); }
    iv top = ipow(G1, k);
    In[k] = pos(sub(top, A));
    In[k].h = fmin(In[k].h, top.h);
    In[k].l = fmin(In[k].l, In[k].h);
  }
  /* q[k]: a neighbour outside the set has k further neighbours in it; h[j]: j of them are on side A. pw[m]: m such neighbours */
  for (int k = 0; k <= D; k++) { q[k] = mul(mul(cb[D][k], ipow(y, D - k)), In[k]); qs = add(qs, q[k]); }
  for (int j = 0; j <= D; j++) { h[j] = O; for (int k = j; k <= D; k++) h[j] = add(h[j], mul(mul(q[k], cb[k][j]), ipow(I(.5), k))); }
  for (int m = 0; m <= D; m++) for (int j = 0; j <= FAR; j++) pw[m][j] = I(m == 0 && j == 0);
  for (int m = 1; m <= D; m++) for (int i = 0; i <= FAR && i <= (m - 1) * D; i++)
    for (int j = 0; j <= D && i + j <= FAR; j++) pw[m][i + j] = add(pw[m][i + j], mul(pw[m - 1][i], h[j]));
  /* W[i][j] = sum of P w over all places with i partners at distance 1 and j at distance 2; rest: the same for more than FAR */
  iv rest = O;
  for (int i = 0; i <= d; i++) for (int j = 0; j <= FAR; j++) W[i][j] = O;
  for (int n = 1; n <= d; n++) {
    iv w = mul(mul(cb[d][n], In[n]), sub(add(I(1), dvd(I(n), I(d))), k0)), all = ipow(qs, d - n);
    for (int j = 0; j <= FAR; j++) all = sub(all, pw[d - n][j]);
    rest = add(rest, mul(w, pos(all)));
    for (int i = 0; i <= n; i++) {
      iv c = mul(mul(w, cb[n][i]), ipow(I(.5), n));
      for (int j = 0; j <= FAR; j++) if (pw[d - n][j].h > 0) W[i][j] = add(W[i][j], mul(c, pw[d - n][j]));
    }
  }
  rest.l = 0;
  /* b gamma <= sqrt(2d/(D x)) and (1+b)/(1+b(m+1)) <= 1 for every pair, which bounds the rest */
  iv M = rest, Gam = mul(rest, Sqrt(dvd(I(2 * d), mul(I(D), x))));
  Gam.l = 0;
  for (int i = 0; i <= d; i++) for (int j = 0; j <= FAR; j++) {
    int m = i + j;
    iv g = add(I(i), dvd(I(2. * d * j), I(D))), b = m ? pos(dvd(sub(Sqrt(dvd(I(m), mul(x, g))), I(1)), I(m + 1))) : O;
    M = add(M, mul(W[i][j], dvd(add(I(1), b), add(I(1), mul(b, I(m + 1))))));
    Gam = add(Gam, mul(W[i][j], mul(b, g)));
  }
  iv Pi = sub(I(1), mul(k0, sub(I(1), rho))), La = add(dvd(sub(add(I(2), l2), mul(I(2), t)), mul(I(2), l2)), mul(I(2), rho));
  M = dvd(M, Pi);
  Gam = dvd(Gam, Pi);
  iv N = add(La, mul(Pi, mul(M, Gam)));
  en e = {dvd(mul(Pi, sub(I(1), M)), mul(mul(I(2), l2), N)), dvd(mul(mul(Pi, Gam), sub(I(1), M)), N)};
  return e;
}

/* ---- one degree ---- */
static iv part(iv f, iv u) { iv a = pos(sub(I(1), mul(f, u))); return dvd(mul(a, a), mul(I(2), f)); } /* from u on: integral of max(0,1-fu) */
static iv lack(const double *f, const double *u, int n) {
  iv t = I(0);
  for (int i = 1; i <= n; i++) t = add(t, sub(part(I(f[i]), I(u[i - 1])), part(I(f[i]), I(u[i]))));
  return t;
}
static void show(iv a, int places) {
  double w = .5000001 * pow(10, -places);
  printf(" %.*f to %.*f |", places, a.l - w, places, a.h + w);
}

int main(int argc, char **argv) {
  static const double small[10][2] = {{.1, .0207}, {.2, .0235}, {.275, .0207}, {.325, .0235}, {.35, .0235}, {.4, .0207}, {.425, .0207},
                                      {.45, .0183}, {.45, .0183}, {.475, .0183}};
  int a = argc > 1 ? atoi(argv[1]) : 5, b = argc > 2 ? atoi(argv[2]) : 64, bad = 0;
  double worst = 1;
  if (a < 3 || b > 64) return 1;
  puts("| d | t | x | theta_0 | C_0 | C_0 - theta_0 | f(0) | f(u_e) | u_e | densities |\n|---|---|---|---|---|---|---|---|---|---|");
  for (int d = a; d <= b; d++) {
    int per = d < 7 ? 1000 : d < 13 ? 400 : 100, cells = d < 7 ? 10000 : d < 13 ? 4000 : 2000, n = 0;
    double t = d < 13 ? small[d - 3][0] : d < 20 ? .525 : d < 36 ? .6 : .7, x = d < 13 ? small[d - 3][1] : d < 20 ? .0143 : d < 36 ? .00865 : .00525;
    static double fl[1001], fh[1001], u[1001];
    iv D = I(d - 1), V = mul(I(2), sub(I(1), dvd(mul(I(2), Sqrt(D)), I(d))));
    do {                                                                   /* h(u) >= V f_i u for u <= u_i, until f_n u_n > 1 */
      n++;
      u[n] = (double)n / per;
      iv f = dvd(mul(dvd(D, I(d)), J(d, u[n], cells)), V);
      fl[n] = f.l, fh[n] = f.h;
    } while (dn(fl[n] * u[n]) <= 1 && n < per);
    if (n == per) { printf("| %d | h does not reach V |\n", d); bad++; continue; }
    for (int i = n - 1; i > 0; i--) fl[i] = fmax(fl[i], fl[i + 1]), fh[i] = fmax(fh[i], fh[i + 1]);
    iv th = {lack(fh, u, n).l, lack(fl, u, n).h}, f1 = {fl[1], fh[1]}, fn = {fl[n], fh[n]}, ue = inv(fn);
    en e = energy(d, t, x);
    iv g = sub(e.C0, th), f0 = sub(sub(I(1), mul(e.zeta, th)), e.C0);
    iv fe = sub(add(f0, mul(ue, sub(e.zeta, half(f1)))), half(mul(mul(ue, ue), mul(f1, e.zeta))));
    int ok = g.l > 0 && f0.l > 0 && fe.l > 0;
    bad += !ok;
    worst = fmin(worst, g.l);
    printf("| %d | %g | %g |", d, t, x);
    show(th, 5), show(e.C0, 5), show(g, 5), show(f0, 3), show(fe, 3), show(ue, 4);
    printf(" %d |%s\n", n, ok ? "" : " FAILS");
    fflush(stdout);
  }
  printf("\n%s Smallest C_0 - theta_0: at least %.5f\n", bad ? "NOT ALL DEGREES PASS." : "All degrees pass.", worst - 5.000001e-6);
  return bad != 0;
}
