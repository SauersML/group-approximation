// Three symmetries A, B, C.  Fixed: the laws of (A,B) and (A,C).  Compare
//   M = largest Tr(BC) found over u in U(k) x U(l) (A = 1 on C^k, -1 on C^l), with multiplicity `mult`
//   V = the transport upper bound: max over couplings p1, p2 of
//       sum cos cos' (p1+p2) + 2 sin sin' sqrt(p1 p2).
// Real orthogonal matrices are used.  usage: two-pair-laws seed trials g a1 a2 mult
//   g generic angles, a1 extra points on the side A=1, a2 on the side A=-1 (angle 0 or pi there)
// The 56 examples: 1 8 2 0 0 1 | 2 8 1 1 0 1 | 3 8 2 1 0 1 | 4 8 1 1 1 1 | 5 8 2 1 1 1 | 5 8 2 1 1 2 | 6 8 1 2 0 1
// Both numbers come from iterations that stop early, so tiny differences of either sign are errors of the computation.
// One difference is real: 0.0038 in the second example of "3 8 2 1 0 1". The bound can be strict, see two-pair-laws-strict.py.
// This is a numerical experiment. No proof uses it.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
typedef vector<double> V; typedef vector<V> Mx;
mt19937 rng;
double U() { return uniform_real_distribution<double>(0, 1)(rng); }
double G() { return normal_distribution<double>(0, 1)(rng); }
struct Law { V th; V s1, s2; };          // generic angles, extra signs of cos on each side
Law rnd(int g, int a1, int a2) {
  Law L; for (int i = 0; i < g; i++) L.th.push_back(M_PI * U());
  for (int i = 0; i < a1; i++) L.s1.push_back(U() < .5 ? 1 : -1);
  for (int i = 0; i < a2; i++) L.s2.push_back(U() < .5 ? 1 : -1);
  return L;
}
// upper bound by mirror ascent with row/column scaling
double upper(const Law& B, const Law& C) {
  int g = B.th.size(), a1 = B.s1.size(), a2 = B.s2.size(), n[2] = {g + a1, g + a2};
  auto cs = [&](const Law& L, int side, int i, double& c, double& s) {
    if (i < g) { c = cos(L.th[i]); s = sin(L.th[i]); }
    else { c = side ? L.s2[i - g] : L.s1[i - g]; s = 0; } };
  Mx p[2]; for (int t = 0; t < 2; t++) p[t] = Mx(n[t], V(n[t], n[t] ? 1.0 / n[t] : 0));
  double best = -1e9;
  for (int it = 0; it < 6000; it++) {
    double eta = 0.5; Mx q[2] = {p[0], p[1]}; double val = 0;
    for (int t = 0; t < 2; t++) for (int i = 0; i < n[t]; i++) for (int j = 0; j < n[t]; j++) {
      double c, s, d, r; cs(B, t, i, c, s); cs(C, t, j, d, r); double grad = c * d; val += c * d * p[t][i][j];
      if (i < g && j < g) { double o = p[1 - t][i][j], m = p[t][i][j]; val += s * r * sqrt(o * m); grad += s * r * min(30.0, sqrt((o + 1e-300) / (m + 1e-300))); }
      q[t][i][j] = (p[t][i][j] + 1e-14) * exp(eta * grad);
    }
    best = max(best, val);
    for (int t = 0; t < 2; t++) for (int k = 0; k < 200; k++) {
      double e = 0;
      for (int i = 0; i < n[t]; i++) { double r = 0; for (double x : q[t][i]) r += x; for (double& x : q[t][i]) x /= r; }
      for (int j = 0; j < n[t]; j++) { double r = 0; for (int i = 0; i < n[t]; i++) r += q[t][i][j]; e += fabs(r - 1); for (int i = 0; i < n[t]; i++) q[t][i][j] /= r; }
      if (e < 1e-12) break;
    }
    p[0] = q[0]; p[1] = q[1];
  }
  return best;
}
// matrix side: B, C as (k+l) x (k+l) matrices; maximize Tr(B u C u^T) by Jacobi rotations inside the two blocks
Mx mat(const Law& L, int mult, int& k, int& l) {
  int g = L.th.size(), a1 = L.s1.size(), a2 = L.s2.size(); k = (g + a1) * mult; l = (g + a2) * mult;
  Mx m(k + l, V(k + l, 0));
  for (int r = 0; r < mult; r++) {
    int o1 = r * (g + a1), o2 = k + r * (g + a2);
    for (int i = 0; i < g; i++) { double c = cos(L.th[i]), s = sin(L.th[i]); m[o1 + i][o1 + i] = c; m[o2 + i][o2 + i] = -c; m[o1 + i][o2 + i] = m[o2 + i][o1 + i] = s; }
    for (int i = 0; i < a1; i++) m[o1 + g + i][o1 + g + i] = L.s1[i];
    for (int i = 0; i < a2; i++) m[o2 + g + i][o2 + g + i] = -L.s2[i];
  }
  return m;
}
void rot(Mx& m, int p, int q, double c, double s) {
  int n = m.size();
  for (int i = 0; i < n; i++) { double a = m[i][p], b = m[i][q]; m[i][p] = c * a + s * b; m[i][q] = -s * a + c * b; }
  for (int i = 0; i < n; i++) { double a = m[p][i], b = m[q][i]; m[p][i] = c * a + s * b; m[q][i] = -s * a + c * b; }
}
double tr(const Mx& a, const Mx& b) { double t = 0; for (size_t i = 0; i < a.size(); i++) for (size_t j = 0; j < a.size(); j++) t += a[i][j] * b[i][j]; return t; }
double lower(const Law& B, const Law& C, int mult, int starts) {
  int k, l; Mx b = mat(B, mult, k, l), c0 = mat(C, mult, k, l); int n = k + l; double best = -1e9;
  for (int st = 0; st < starts; st++) {
    Mx c = c0;
    for (int r = 0; r < 6 * n * n; r++) { int p = rng() % n, q = rng() % n; if (p == q || (p < k) != (q < k)) continue; double t = 2 * M_PI * U(); rot(c, p, q, cos(t), sin(t)); }
    double old = tr(b, c);
    for (int sw = 0; sw < 3000; sw++) {
      for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) if ((p < k) == (q < k)) {
        // f(t) = x0 + x1 cos t + y1 sin t + x2 cos 2t + y2 sin 2t : fit from the matrix entries
        double x1 = 0, y1 = 0; for (int i = 0; i < n; i++) if (i != p && i != q) { x1 += 2 * (b[p][i] * c[p][i] + b[q][i] * c[q][i]); y1 += 2 * (b[p][i] * c[q][i] - b[q][i] * c[p][i]); }
        double db = (b[p][p] - b[q][q]) / 2, dc = (c[p][p] - c[q][q]) / 2, ob = b[p][q], oc = c[p][q];
        double x2 = 2 * (db * dc + ob * oc), y2 = 2 * (db * oc - ob * dc);
        auto f = [&](double t) { return x1 * cos(t) + y1 * sin(t) + x2 * cos(2 * t) + y2 * sin(2 * t); };
        double bt = 0, bf = f(0); for (int g = 0; g < 12; g++) { double t = 2 * M_PI * g / 12, v = f(t); if (v > bf + 1e-12) { bf = v; bt = t; } }
        for (int z = 0; z < 4; z++) { double d1 = -x1 * sin(bt) + y1 * cos(bt) - 2 * x2 * sin(2 * bt) + 2 * y2 * cos(2 * bt), d2 = -x1 * cos(bt) - y1 * sin(bt) - 4 * x2 * cos(2 * bt) - 4 * y2 * sin(2 * bt); if (d2 < -1e-12) { double t = bt - d1 / d2; if (f(t) >= f(bt)) bt = t; } }
        if (f(bt) > f(0)) rot(c, p, q, cos(bt), sin(bt));
      }
      double v = tr(b, c); if (v - old < 1e-11) break; old = v;
    }
    best = max(best, tr(b, c));
  }
  return best / mult;
}
int main(int n, char** v) {
  rng.seed(atoi(v[1])); int T = atoi(v[2]), g = atoi(v[3]), a1 = atoi(v[4]), a2 = atoi(v[5]), mult = atoi(v[6]);
  double w = -9; int bad = 0;
  for (int t = 0; t < T; t++) {
    Law B = rnd(g, a1, a2), C = rnd(g, a1, a2); double up = upper(B, C), lo = lower(B, C, mult, 12); w = max(w, up - lo); if (up - lo > 2e-3) bad++;
    if (t < 8) printf("matrices %.5f  bound %.5f  difference %.5f\n", lo, up, up - lo);
  }
  printf("g=%d a1=%d a2=%d mult=%d: worst difference %.5f, more than 0.002 in %d of %d\n", g, a1, a2, mult, w, bad, T);
}
