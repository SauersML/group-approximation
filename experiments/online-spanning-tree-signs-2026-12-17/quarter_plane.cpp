// Complex size of block 0: l = r exp(i theta).  Is Im v_l(U) >= 0 (kind v), Im s_l(U) >= 0
// (kind s), both from the dual recursion of real_sizes.cpp?  For the first series: kind x (s_l = l f/2).
// theta = 90 degrees is the strongest form: then v_l(U) = integral of l^2/(l^2+y^2) dmu(y), mu >= 0.
// Search for the smallest value of Im / |.| over U and r.
// Usage: cx kind n theta_degrees restarts steps seed seconds
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <ctime>
#include <complex>
#include <vector>
#include <map>
#include <random>
#include <algorithm>
using namespace std;
typedef long double R; typedef complex<R> T; typedef vector<T> Ser; typedef vector<int> St;
static char kind;
static Ser conv(const Ser &a, const Ser &b) {
  int N = a.size(); Ser r(N);
  for (int m = 0; m < N; m++) for (int x = m;; x = (x - 1) & m) { r[m] += a[x] * b[m ^ x]; if (!x) break; }
  return r;
}
static Ser sfromrho(const Ser &rho) {
  int N = rho.size(); Ser s(N);
  for (int m = 1; m < N; m++) { s[m] = rho[m]; for (int x = (m - 1) & m; x; x = (x - 1) & m) s[m] -= rho[x] * s[m ^ x]; }
  return s;
}
static map<St, int> idx; static vector<St> states;
static void gen(int n, int pos, St cur) {
  if (pos == n) { if (!cur.empty()) { sort(cur.begin(), cur.end()); states.push_back(cur); } return; }
  gen(n, pos + 1, cur);
  for (size_t b = 0; b < cur.size(); b++) { St c = cur; c[b] |= 1 << pos; gen(n, pos + 1, c); }
  cur.push_back(1 << pos); gen(n, pos + 1, cur);
}
static int look(St s) { sort(s.begin(), s.end()); return idx.at(s); }
static vector<T> Psi, sz;
static Ser ser(int b, const St &u, bool h) {   // (size/2) Psi(b + V), or f(b + V) when h
  int N = 1 << u.size(); Ser r(N);
  for (int V = 1; V < N; V++) {
    St x(1, b); for (size_t t = 0; t < u.size(); t++) if (V >> t & 1) x.push_back(u[t]);
    T p = Psi[look(x)]; r[V] = h ? p : p * sz[b] * (R)0.5;
  }
  r[0] = h ? 0 : 1; return r;
}
static T coef(const St &s) {
  int m = s.size(); T tot = 0;
  for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
    St u; for (int t = 0; t < m; t++) if (t != i && t != j) u.push_back(s[t]);
    int k = s[i] | s[j], N = 1 << u.size(); T a = sz[s[i]], b = sz[s[j]], c = sz[k], al = a / c, be = b / c;
    if (kind != 'x') {
      Ser ri = ser(s[i], u, 0), rj = ser(s[j], u, 0), rk = ser(k, u, 0);
      Ser si = sfromrho(ri), sj = sfromrho(rj), sk = sfromrho(rk), di(N), dj(N);
      for (int V = 0; V < N; V++) { di[V] = sk[V] - si[V]; dj[V] = sk[V] - sj[V]; }
      Ser P = conv(ri, di), Q = conv(rj, dj), PQ = conv(P, Q), rr = conv(ri, rj), A(N);
      for (int V = 0; V < N; V++) A[V] = ((R)2 - be) * al * P[V] + ((R)2 - al) * be * Q[V] + al * be * PQ[V] + (V ? (T)0 : al * be);
      for (int x = 0; x < N; x++) tot += (R)2 * rr[x] * A[(N - 1) ^ x];
    } else {
      if (m == 2) { tot += (R)2 * al * be; continue; }
      Ser hi = ser(s[i], u, 1), hj = ser(s[j], u, 1), hk = ser(k, u, 1); hi[0] = hj[0] = hk[0] = 0;
      T lin = (R)4 / c * ((a * a + a * b + b * b) * hk[N - 1] - a * a * hi[N - 1] - b * b * hj[N - 1]), q = 0;
      for (int x = 0; x < N; x++) { int y = (N - 1) ^ x; q += (R)2 * hi[x] * hj[y] + hk[x] * hk[y] - (R)2 * (hi[x] + hj[x]) * hk[y]; }
      tot += (R)0.5 * (lin + a * b * q);
    }
  }
  if (kind == 'x' && m > 2) for (int i = 0; i < m; i++) {
    St u; for (int t = 0; t < m; t++) if (t != i) u.push_back(s[t]);
    int N = 1 << u.size();
    for (int V = 1; V < N - 1; V++) {
      St x(1, s[i]), y(1, s[i]);
      for (size_t t = 0; t < u.size(); t++) (V >> t & 1 ? x : y).push_back(u[t]);
      tot += (R)0.5 * sz[s[i]] * Psi[look(x)] * Psi[look(y)];
    }
  }
  return tot / (R)(2 * m - 1);
}
static R value(int n, R th, const vector<R> &a) {
  sz.assign(1 << n, 0);
  for (int m = 1; m < 1 << n; m++) { T s = 0; if (m & 1) s = polar(a[0], th); for (int t = 1; t < n; t++) if (m >> t & 1) s += a[t]; sz[m] = s; }
  Psi.assign(states.size(), 0);
  for (size_t q = 0; q < states.size(); q++) if (states[q].size() > 1) Psi[q] = coef(states[q]);
  St u; for (int t = 1; t < n; t++) u.push_back(1 << t);
  Ser r = ser(1, u, 0); T v = kind == 's' ? sfromrho(r).back() : r.back();
  return imag(v) / abs(v);
}
int main(int c, char **v) {
  kind = v[1][0]; int n = atoi(v[2]); R th = atof(v[3]) * acosl(-1) / 180; int rs = atoi(v[4]), st = atoi(v[5]);
  mt19937_64 g(atoi(v[6])); normal_distribution<double> no; uniform_real_distribution<double> un;
  gen(n, 0, St()); stable_sort(states.begin(), states.end(), [](const St &a, const St &b) { return a.size() < b.size(); });
  for (size_t i = 0; i < states.size(); i++) idx[states[i]] = i;
  R best = 1e30L; vector<R> ba; time_t stop = time(0) + atol(v[7]); int done = 0; long vals = 0;
  for (int r = 0; r < rs && time(0) < stop; r++) {
    double span = 0.5 + 2.5 * un(g); vector<R> a(n);
    for (int i = 0; i < n; i++) a[i] = expl(span * (2 * un(g) - 1));
    R f = value(n, th, a); double step = 1;
    for (int q = 0; q < st && time(0) < stop; q++) {
      vector<R> b = a; int one = un(g) < 0.5 ? int(n * un(g)) : -1;
      for (int i = 0; i < n; i++) if (one < 0 || i == one) b[i] *= expl(step * no(g));
      R lo = b[0], hi = b[0]; for (R x : b) { lo = min(lo, x); hi = max(hi, x); }
      if (hi / lo > 300) continue;
      R h = value(n, th, b); vals++;
      if (h < f) { f = h; a = b; step *= 1.3; if (step > 2) step = 2; } else { step *= 0.93; if (step < 1e-3) step = 1e-3; }
    }
    if (f < best) { best = f; ba = a; }
    done++;
  }
  printf("%c n=%d theta=%s  smallest Im/|.| = %.8Lg  at |l|=1, others", kind, n, v[3], best);
  for (int i = 1; i < n; i++) printf(" %.5Lg", ba[i] / ba[0]);
  printf("   restarts %d, values %ld\n", done, vals);
}
