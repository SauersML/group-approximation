// Dual series of the online spanning tree equation, integer block sizes, all monomials of
// weight <= W, fixed point numbers with 704 bits after the point. No library needed.
//   rho_i = 1 + (i/2) dPsi/dZ_i,  sigma_i = 1/rho_i = 1 - s_i,
//   (2E-1) Psi = sum_{i,j} Z_i Z_j F_ij,   k = i+j, a = i/k, b = j/k,
//   F_ij = 2 rho_i rho_j - 2 a rho_j Y_ik - 2 b rho_i Y_jk + a b Y_ik Y_jk,  Y_ik = rho_i^2 sigma_k.
// Output: (1) for all k and all monomials m with weight(m) + k + 1 <= W: is s_(k+1)[m] - s_k[m] > 0?
//         (2) the coefficients of Psi and s_1 on the line of single blocks, in hexadecimal.
// Usage: line W        g++ -O2 -std=c++17 -o line dual_series.cpp     one processor, below 2 GB for W = 40
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
#include <cmath>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64;
const int L = 12;                                       // limb 11 is the integer part (two's complement)
struct X { u64 v[L]; };
static const X ZERO = {{0}};
static inline bool neg(const X &a) { return a.v[L - 1] >> 63; }
static inline void add(X &a, const X &b) { u64 c = 0; for (int i = 0; i < L; i++) { u128 t = (u128)a.v[i] + b.v[i] + c; a.v[i] = (u64)t; c = t >> 64; } }
static inline X negate_(const X &a) { X r; u64 c = 1; for (int i = 0; i < L; i++) { u128 t = (u128)(~a.v[i]) + c; r.v[i] = (u64)t; c = t >> 64; } return r; }
static inline void sub(X &a, const X &b) { add(a, negate_(b)); }
static inline X mul(X a, X b) {
  bool s = false; if (neg(a)) { a = negate_(a); s = !s; } if (neg(b)) { b = negate_(b); s = !s; }
  u64 r[2 * L] = {0};
  for (int i = 0; i < L; i++) { if (!a.v[i]) continue; u64 c = 0;
    for (int j = max(0, L - 3 - i); j < L; j++) { u128 t = (u128)a.v[i] * b.v[j] + r[i + j] + c; r[i + j] = (u64)t; c = t >> 64; }
    r[i + L] += c; }
  X q; for (int i = 0; i < L; i++) q.v[i] = r[i + L - 1];
  return s ? negate_(q) : q;
}
static inline X times(X a, u64 n, u64 d) {              // a n / d
  bool s = neg(a); if (s) a = negate_(a);
  u64 c = 0; for (int i = 0; i < L; i++) { u128 t = (u128)a.v[i] * n + c; a.v[i] = (u64)t; c = t >> 64; }
  u64 r = 0; for (int i = L - 1; i >= 0; i--) { u128 t = ((u128)r << 64) | a.v[i]; a.v[i] = (u64)(t / d); r = (u64)(t % d); }
  return s ? negate_(a) : a;
}
static double dbl(X a) { bool s = neg(a); if (s) a = negate_(a); double r = 0; for (int i = 0; i < L; i++) r += ldexp((double)a.v[i], 64 * (i - L + 1)); return s ? -r : r; }
static int W;
typedef vector<int> P;                                  // multiplicities of 1, 2, ..., W
static vector<P> mon; static map<P, int> idx; static vector<int> wt, dg;
static vector<vector<pair<int, int>>> rng;              // rng[w][d] = [from, to)
static void gen(int part, int left, P &c, vector<P> &out) {
  if (!left) { out.push_back(c); return; }
  if (!part) return;
  for (int m = 0; m * part <= left; m++) { c[part - 1] = m; gen(part - 1, left - m * part, c, out); }
  c[part - 1] = 0;
}
static vector<vector<vector<vector<vector<int>>>>> tab; // tab[u1][e1][u2][e2] = indices of sums
static const vector<int> &table(int u1, int e1, int u2, int e2) {
  vector<int> &t = tab[u1][e1][u2][e2];
  if (t.empty()) {
    auto A = rng[u1][e1], B = rng[u2][e2]; t.reserve((size_t)(A.second - A.first) * (B.second - B.first));
    for (int p = A.first; p < A.second; p++) for (int q = B.first; q < B.second; q++) {
      P s = mon[p]; for (int i = 0; i < W; i++) s[i] += mon[q][i];
      t.push_back(idx.at(s));
    }
  }
  return t;
}
typedef vector<X> S;
// r[m] += (A B)[m] for m of weight u and degree e; parts of degree f of A with f0 <= f <= f1
static void prod(S &r, const S &A, const S &B, int u, int e, int f0, int f1) {
  for (int e1 = f0; e1 <= f1; e1++) for (int u1 = e1; u1 <= u; u1++) {
    int e2 = e - e1, u2 = u - u1; if (e2 > u2 || (e1 == 0 && u1) || (e2 == 0 && u2)) continue;
    auto a = rng[u1][e1], b = rng[u2][e2]; if (a.first == a.second || b.first == b.second) continue;
    const int *t = table(u1, e1, u2, e2).data();
    for (int p = a.first; p < a.second; p++) { const X x = A[p]; for (int q = b.first; q < b.second; q++) add(r[*t++], mul(x, B[q])); }
  }
}
int main(int c, char **v) {
  W = atoi(v[1]); vector<int> cum(W + 2, 0);
  rng.assign(W + 1, vector<pair<int, int>>(W + 2, {0, 0}));
  for (int w = 0; w <= W; w++) {
    vector<P> o; P z(W, 0); gen(W, w, z, o);
    auto deg = [](const P &p) { int d = 0; for (int x : p) d += x; return d; };
    stable_sort(o.begin(), o.end(), [&](const P &a, const P &b) { return deg(a) < deg(b); });
    for (auto &p : o) { int d = deg(p), n = mon.size(); if (rng[w][d].second == 0) rng[w][d].first = n; rng[w][d].second = n + 1; idx[p] = n; mon.push_back(p); wt.push_back(w); dg.push_back(d); }
    cum[w] = mon.size();
  }
  printf("W = %d, monomials %zu\n", W, mon.size()); fflush(stdout);
  tab.assign(W + 1, vector<vector<vector<vector<int>>>>(W + 1, vector<vector<vector<int>>>(W + 1, vector<vector<int>>(W + 1))));
  S Psi(mon.size(), ZERO); X one = ZERO; one.v[L - 1] = 1;
  vector<S> rho(W + 1), s(W + 1); vector<vector<S>> Y(W + 1, vector<S>(W + 1)), Rr(W + 1, vector<S>(W + 1));
  for (int i = 1; i <= W; i++) {
    rho[i].assign(cum[W - i], ZERO); s[i] = rho[i]; rho[i][0] = one;
    for (int k = i + 1; k <= W; k++) { Y[i][k].assign(cum[W - k], ZERO); Rr[i][k] = Y[i][k]; }
  }
  for (int e = 0; e + 2 <= W; e++) {
    for (int k = 2; k <= W; k++) for (int u = e; u <= W - k; u++) {
      if ((e == 0) != (u == 0)) continue;
      auto g = rng[u][e]; if (g.first == g.second) continue;
      // s_k = v_k - v_k s_k
      if (e) { S t(mon.size() > (size_t)cum[u] ? cum[u] : mon.size(), ZERO); prod(t, rho[k], s[k], u, e, 1, e - 1);
        for (int m = g.first; m < g.second; m++) { s[k][m] = rho[k][m]; sub(s[k][m], t[m]); } }
      for (int i = 1; i < k; i++) {                     // R = rho_i (1 - s_k), Y = rho_i R
        S t(cum[u], ZERO); if (e) prod(t, rho[i], s[k], u, e, 0, e - 1);
        for (int m = g.first; m < g.second; m++) { Rr[i][k][m] = rho[i][m]; sub(Rr[i][k][m], t[m]); }
        prod(Y[i][k], rho[i], Rr[i][k], u, e, 0, e);
      }
      for (int i = 1; 2 * i <= k; i++) {
        int j = k - i; S A(cum[u], ZERO), B(cum[u], ZERO), F(cum[u], ZERO);
        for (int m = 0; m < cum[u]; m++) if (dg[m] <= e) {
          A[m] = times(rho[i][m], 2, 1); sub(A[m], times(Y[i][k][m], 2 * i, k));        // 2 rho_i - 2 a Y_ik
          B[m] = times(Y[i][k][m], (u64)i * j, (u64)k * k); sub(B[m], times(rho[i][m], 2 * j, k)); // a b Y_ik - 2 b rho_i
        }
        prod(F, A, rho[j], u, e, 0, e); prod(F, B, Y[j][k], u, e, 0, e);
        for (int m = g.first; m < g.second; m++) {
          P q = mon[m]; q[i - 1]++; q[j - 1]++; add(Psi[idx.at(q)], times(F[m], i == j ? 1 : 2, 2 * e + 3));
        }
      }
    }
    for (int i = 1; i <= W; i++) for (int u = e + 1; u <= W - i; u++) {
      auto g = rng[u][e + 1];
      for (int m = g.first; m < g.second; m++) { P q = mon[m]; q[i - 1]++; rho[i][m] = times(Psi[idx.at(q)], (u64)i * q[i - 1], 2); }
    }
    fprintf(stderr, "degree %d done\n", e + 2);
  }
  for (int e = 1; e < W; e++) for (int u = e; u <= W - 1; u++) {   // s_1 up to the last degree
    auto g = rng[u][e]; S t(cum[u], ZERO); prod(t, rho[1], s[1], u, e, 1, e - 1);
    for (int m = g.first; m < g.second; m++) { s[1][m] = rho[1][m]; sub(s[1][m], t[m]); }
  }
  long good = 0, bad = 0, low = 0; double worst = 1e300; int wk = 0, wm = 0;
  for (int k = 1; k < W; k++) for (int m = 1; m < cum[W - k - 1]; m++) {
    X d = s[k + 1][m]; sub(d, s[k][m]); if (neg(d)) { bad++; if (bad < 20) { printf("NEGATIVE k=%d monomial", k); for (int i = 0; i < W; i++) if (mon[m][i]) printf(" %d^%d", i + 1, mon[m][i]); printf("  %.6g\n", dbl(d)); } } else good++;
    double sk = dbl(s[k][m]); if (sk <= 0) low++;
    int a = 0; while (!mon[m][a]) a++; a++;              // smallest block in m
    double e = k * dbl(d) / sk * (k + a) / (2.0 * a); if (e < worst) { worst = e; wk = k; wm = m; }
  }
  printf("differences s_(k+1) - s_k: positive %ld, negative %ld; s_k <= 0: %ld\n", good, bad, low);
  printf("smallest k (s_(k+1)-s_k)/s_k * (k+a)/(2a), a = smallest block: %.6f at k = %d, monomial", worst, wk);
  for (int i = 0; i < W; i++) if (mon[wm][i]) printf(" %d^%d", i + 1, mon[wm][i]);
  printf("\n");
  for (int w = 0; w < 2; w++) for (int n = 1 + !w; n <= W - w; n++) {
    P q(W, 0); q[0] = n; X x = w ? s[1][idx.at(q)] : Psi[idx.at(q)];
    printf("%s %d ", w ? "s1" : "Psi", n); for (int i = L - 1; i >= 0; i--) printf("%016llx", (unsigned long long)x.v[i]); printf("  %.12g\n", dbl(x));
  }
}
