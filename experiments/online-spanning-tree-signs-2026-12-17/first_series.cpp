// The sign property in the first series (variables x), integer block sizes, all monomials of
// weight <= W, 704 bits. Uses the number type and the tables of dual_series.cpp.
//   G = 2 sum x_i/i - H, h_i = dH/dx_i, k = i+j,
//   (2E-1) H = 1/2 sum_i i x_i h_i^2 + 1/4 sum_{i,j} i j x_i x_j Q_ij,
//   i j Q_ij = 4ij/k^2 + (4/k) [(k^2-ij) h_k - i^2 h_i - j^2 h_j] + ij [2 h_i h_j + h_k^2 - 2 (h_i+h_j) h_k].
// Tests: every coefficient of H of degree >= 2 is > 0, and every coefficient of
// (k+1) h_(k+1) - k h_k is > 0. The second one implies the same property in the dual variables.
// Usage: linex W
#define main main_dual
#include "dual_series.cpp"
#undef main
int main(int c, char **v) {
  W = atoi(v[1]); vector<int> cum(W + 2, 0);
  rng.assign(W + 1, vector<pair<int, int>>(W + 2, {0, 0}));
  auto deg = [](const P &p) { int d = 0; for (int x : p) d += x; return d; };
  for (int w = 0; w <= W; w++) {
    vector<P> o; P z(W, 0); gen(W, w, z, o);
    stable_sort(o.begin(), o.end(), [&](const P &a, const P &b) { return deg(a) < deg(b); });
    for (auto &p : o) { int d = deg(p), n = mon.size(); if (rng[w][d].second == 0) rng[w][d].first = n; rng[w][d].second = n + 1; idx[p] = n; mon.push_back(p); }
    cum[w] = mon.size();
  }
  printf("first series, W = %d, monomials %zu\n", W, mon.size()); fflush(stdout);
  tab.assign(W + 1, vector<vector<vector<vector<int>>>>(W + 1, vector<vector<vector<int>>>(W + 1, vector<vector<int>>(W + 1))));
  S H(mon.size(), ZERO); vector<S> h(W + 1); X one = ZERO; one.v[L - 1] = 1;
  for (int i = 1; i <= W; i++) h[i].assign(cum[W - i], ZERO);
  for (int e = 0; e + 2 <= W; e++) {
    for (int k = 2; k <= W; k++) for (int u = e; u <= W - k; u++) {
      if ((e == 0) != (u == 0)) continue;
      auto g = rng[u][e]; if (g.first == g.second) continue;
      S kk(cum[u], ZERO); if (e >= 2) prod(kk, h[k], h[k], u, e, 1, e - 1);
      for (int i = 1; 2 * i <= k; i++) {
        int j = k - i; S q(cum[u], ZERO), r(cum[u], ZERO);
        if (e >= 2) {                                   // 2 h_i (h_j - h_k) - 2 h_j h_k
          S B(cum[u], ZERO); for (int m = 0; m < cum[u]; m++) { B[m] = h[j][m]; sub(B[m], h[k][m]); }
          prod(q, h[i], B, u, e, 1, e - 1); prod(r, h[j], h[k], u, e, 1, e - 1);
        }
        for (int m = g.first; m < g.second; m++) {
          X t = q[m]; sub(t, r[m]); add(t, t); add(t, kk[m]); t = times(t, (u64)i * j, 1);
          add(t, times(h[k][m], 4 * ((u64)k * k - (u64)i * j), k));
          sub(t, times(h[i][m], 4 * (u64)i * i, k)); sub(t, times(h[j][m], 4 * (u64)j * j, k));
          if (e == 0) add(t, times(one, 4 * (u64)i * j, (u64)k * k));
          P p = mon[m]; p[i - 1]++; p[j - 1]++; add(H[idx.at(p)], times(t, i == j ? 1 : 2, 4 * (2 * e + 3)));
        }
      }
    }
    if (e >= 1) for (int i = 1; i <= W; i++) for (int u = e + 1; u <= W - i; u++) {   // 1/2 i x_i h_i^2
      auto g = rng[u][e + 1]; if (g.first == g.second) continue;
      S q(cum[u], ZERO); prod(q, h[i], h[i], u, e + 1, 1, e);
      for (int m = g.first; m < g.second; m++) { P p = mon[m]; p[i - 1]++; add(H[idx.at(p)], times(q[m], i, 2 * (2 * e + 3))); }
    }
    for (int i = 1; i <= W; i++) for (int u = e + 1; u <= W - i; u++) {
      auto g = rng[u][e + 1];
      for (int m = g.first; m < g.second; m++) { P p = mon[m]; p[i - 1]++; h[i][m] = times(H[idx.at(p)], p[i - 1], 1); }
    }
    fprintf(stderr, "degree %d done\n", e + 2);
  }
  long hp = 0, hn = 0, good = 0, bad = 0; double worst = 1e300; int wk = 0, wm = 0;
  for (size_t m = 0; m < mon.size(); m++) if (deg(mon[m]) >= 2) (dbl(H[m]) > 0 ? hp : hn)++;
  for (int k = 1; k < W; k++) for (int m = 1; m < cum[W - k - 1]; m++) {
    X a = times(h[k][m], k, 1), d = times(h[k + 1][m], k + 1, 1); sub(d, a);
    if (dbl(d) > 0) good++;
    else if (++bad < 20) { printf("NOT POSITIVE k=%d monomial", k); for (int i = 0; i < W; i++) if (mon[m][i]) printf(" %d^%d", i + 1, mon[m][i]); printf("  %.6g\n", dbl(d)); }
    int s = 0; while (!mon[m][s]) s++; s++;
    double e = k * dbl(d) / dbl(a) * (k + s) / (2.0 * s); if (e < worst) { worst = e; wk = k; wm = m; }
  }
  printf("H: positive %ld, not positive %ld\n", hp, hn);
  printf("differences (k+1)h_(k+1) - k h_k: positive %ld, not positive %ld\n", good, bad);
  printf("smallest relative difference times (k+a)/(2a), a = smallest block: %.6f at k = %d, monomial", worst, wk);
  for (int i = 0; i < W; i++) if (mon[wm][i]) printf(" %d^%d", i + 1, mon[wm][i]);
  printf("\n");
  for (int n = 2; n <= W; n++) { P q(W, 0); q[0] = n; printf("a %d %.15g\n", n, dbl(H[idx.at(q)])); }
}
