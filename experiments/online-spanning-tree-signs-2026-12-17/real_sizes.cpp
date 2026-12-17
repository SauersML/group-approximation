// Dual series of the online spanning tree equation for blocks of real sizes.
// Psi(T) = coefficient of prod Z_t for different labelled blocks t in T.
// (2|T|-1) Psi(T) = 2 sum_{i<j in T} [rho_i rho_j A_ij](T - i - j),
//   rho_i(V) = (a_i/2) Psi(V + i) for V nonempty, 1 for V empty; s_i = 1 - 1/rho_i;
//   A_ij = ab + (2-b) a P + (2-a) b Q + a b P Q, a = a_i/a_k, b = a_j/a_k, k = i+j merged,
//   P = rho_i (s_k - s_i), Q = rho_j (s_k - s_j).
// Block 0 has size l = 1/lambda. We follow the Taylor series in lambda to order K.
// Target: s_l(U) >= 0 and it does not increase in lambda, for every set U of other blocks.
// The search looks for the smallest value of
//   c_k = (-lambda)^k [eps^k] s_l(U) / s_l(U) * ((l+A)/A)^k,  A = total size of U,
// which is k+1 for one block. A negative value for k = 1 is a counterexample.
// Usage: el n mode restarts steps seed seconds    (n = number of blocks with block 0)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <ctime>
#include <vector>
#include <map>
#include <random>
#include <algorithm>
using namespace std;
typedef long double R;
static int K = 1;
const int KM = 9;
struct T { R c[KM]; };
static T con(R x) { T t; t.c[0] = x; for (int i = 1; i <= K; i++) t.c[i] = 0; return t; }
static inline T add(const T &a, const T &b) { T t; for (int i = 0; i <= K; i++) t.c[i] = a.c[i] + b.c[i]; return t; }
static inline T sub(const T &a, const T &b) { T t; for (int i = 0; i <= K; i++) t.c[i] = a.c[i] - b.c[i]; return t; }
static inline T scl(R s, const T &a) { T t; for (int i = 0; i <= K; i++) t.c[i] = s * a.c[i]; return t; }
static inline void acc(T &r, const T &a, const T &b) {
  for (int i = 0; i <= K; i++) for (int j = 0; i + j <= K; j++) r.c[i + j] += a.c[i] * b.c[j];
}
static inline T mul(const T &a, const T &b) { T t = con(0); acc(t, a, b); return t; }
static T inv(const T &a) {
  T t; t.c[0] = 1 / a.c[0];
  for (int i = 1; i <= K; i++) { R s = 0; for (int j = 1; j <= i; j++) s += a.c[j] * t.c[i - j]; t.c[i] = -s / a.c[0]; }
  return t;
}
typedef vector<T> Ser;                       // indexed by subsets
static Ser conv(const Ser &a, const Ser &b) {
  int N = a.size(); Ser r(N);
  for (int m = 0; m < N; m++) {
    r[m] = con(0);
    for (int x = m;; x = (x - 1) & m) { acc(r[m], a[x], b[m ^ x]); if (!x) break; }
  }
  return r;
}
static Ser sfromrho(const Ser &rho) {        // s = 1 - 1/rho, rho = 1 + v:  s = v - v s
  int N = rho.size(); Ser s(N); s[0] = con(0);
  for (int m = 1; m < N; m++) {
    s[m] = rho[m];
    for (int x = (m - 1) & m; x; x = (x - 1) & m) { T t = mul(rho[x], s[m ^ x]); s[m] = sub(s[m], t); }
  }
  return s;
}
typedef vector<int> St;                      // sorted disjoint masks
static map<St, int> idx;
static vector<St> states;
static vector<vector<int>> plan;             // for each state, pair after pair: indices of i+V, j+V, k+V
static void gen(int n, int pos, St cur) {
  if (pos == n) { if (!cur.empty()) { sort(cur.begin(), cur.end()); states.push_back(cur); } return; }
  gen(n, pos + 1, cur);
  for (size_t b = 0; b < cur.size(); b++) { St c = cur; c[b] |= 1 << pos; gen(n, pos + 1, c); }
  cur.push_back(1 << pos); gen(n, pos + 1, cur);
}
static int look(St s) { sort(s.begin(), s.end()); return idx.at(s); }
static void prepare(int n) {
  gen(n, 0, St());
  stable_sort(states.begin(), states.end(), [](const St &a, const St &b) { return a.size() < b.size(); });
  for (size_t i = 0; i < states.size(); i++) idx[states[i]] = i;
  plan.resize(states.size());
  for (size_t q = 0; q < states.size(); q++) {
    const St &s = states[q]; int m = s.size();
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
      St u; for (int t = 0; t < m; t++) if (t != i && t != j) u.push_back(s[t]);
      int N = 1 << u.size();
      for (int w = 0; w < 3; w++) for (int V = 0; V < N; V++) {
        St x; x.push_back(w == 0 ? s[i] : w == 1 ? s[j] : (s[i] | s[j]));
        for (size_t t = 0; t < u.size(); t++) if (V >> t & 1) x.push_back(u[t]);
        plan[q].push_back(look(x));
      }
    }
  }
}
static vector<T> Psi, size_, isize;
static void run(int n, const vector<R> &a) {
  int F = 1 << n; size_.assign(F, con(0)); isize.assign(F, con(0));
  for (int m = 1; m < F; m++) {
    T s = con(0);
    if (m & 1) { T lam = con(1 / a[0]); if (K) lam.c[1] = 1; s = inv(lam); }
    for (int t = 1; t < n; t++) if (m >> t & 1) s.c[0] += a[t];
    size_[m] = s; isize[m] = inv(s);
  }
  Psi.resize(states.size());
  for (size_t q = 0; q < states.size(); q++) {
    const St &s = states[q]; int m = s.size();
    if (m == 1) { Psi[q] = scl(2, isize[s[0]]); continue; }   // so that (a/2) Psi = 1
    const int *pl = plan[q].data(); int N = 1 << (m - 2); T tot = con(0);
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
      int k = s[i] | s[j]; Ser r[3]; int who[3] = {s[i], s[j], k};
      for (int w = 0; w < 3; w++) {
        r[w].resize(N); T h = scl(0.5L, size_[who[w]]);
        for (int V = 0; V < N; V++) r[w][V] = mul(h, Psi[*pl++]);
      }
      Ser si = sfromrho(r[0]), sj = sfromrho(r[1]), sk = sfromrho(r[2]);
      Ser di(N), dj(N);
      for (int V = 0; V < N; V++) { di[V] = sub(sk[V], si[V]); dj[V] = sub(sk[V], sj[V]); }
      Ser P = conv(r[0], di), Q = conv(r[1], dj), PQ = conv(P, Q), rr = conv(r[0], r[1]);
      T al = mul(size_[s[i]], isize[k]), be = mul(size_[s[j]], isize[k]), ab = mul(al, be);
      T c1 = sub(scl(2, al), ab), c2 = sub(scl(2, be), ab);
      Ser A(N);
      for (int V = 0; V < N; V++) {
        A[V] = add(mul(c1, P[V]), mul(c2, Q[V])); A[V] = add(A[V], mul(ab, PQ[V])); if (!V) A[V] = add(A[V], ab);
      }
      for (int x = 0; x < N; x++) acc(tot, rr[x], A[(N - 1) ^ x]);
    }
    Psi[q] = scl(2.0L / (2 * m - 1), tot);
  }
}
static Ser sl(int n, int who) {              // s_l(V), l = block who, V in the others
  int N = 1 << (n - 1); Ser r(N); T h = scl(0.5L, size_[1 << who]);
  for (int V = 0; V < N; V++) {
    St x(1, 1 << who); int b = 0;
    for (int t = 0; t < n; t++) if (t != who) { if (V >> b & 1) x.push_back(1 << t); b++; }
    r[V] = mul(h, Psi[look(x)]);
  }
  return sfromrho(r);
}
static R value(int n, int mode, const vector<R> &a, R *s0) {
  run(n, a); T t;
  if (mode == 0 || mode == 4) { St x; for (int i = 0; i < n; i++) x.push_back(1 << i); t = Psi[look(x)]; }
  else t = sl(n, mode == 2 ? 1 : 0).back();
  if (s0) *s0 = t.c[0];
  R e = -t.c[1] / a[0] / t.c[0];             // a d/da = - lambda d/dlambda
  if (mode >= 5) {
    if (mode >= 7) { St x; for (int i = 0; i < n; i++) x.push_back(1 << i); t = Psi[look(x)]; e = 1 - t.c[1] / a[0] / t.c[0]; }
    R A = 0, m = a[1]; for (int i = 1; i < n; i++) { A += a[i]; m = min(m, a[i]); }
    return mode % 2 ? e * (a[0] + m) / (2 * m) - 1 : 1 - e * (a[0] + A) / (2 * A);
  }
  return mode == 0 ? 1 - e : mode == 1 ? 2 - e : mode == 2 ? 1 - e : mode == 3 ? e : 1 + e;
}
int main(int c, char **v) {
  int n = atoi(v[1]), k = atoi(v[2]), rs = atoi(v[3]), st = atoi(v[4]); K = 1;
  mt19937_64 g(atoi(v[5])); normal_distribution<double> no; uniform_real_distribution<double> un;
  prepare(n);
  R best = 1e30L, low = 1e30L; vector<R> ba; time_t stop = time(0) + atol(v[6]); int done = 0; long vals = 0;
  for (int r = 0; r < rs && time(0) < stop; r++) {
    double span = 0.5 + 3 * un(g); vector<R> a(n);
    for (int i = 0; i < n; i++) a[i] = expl(span * (2 * un(g) - 1));
    R s0, f = value(n, k, a, &s0); low = min(low, s0); double step = 1;
    for (int q = 0; q < st && time(0) < stop; q++) {
      vector<R> b = a; int one = un(g) < 0.5 ? int(n * un(g)) : -1;
      for (int i = 0; i < n; i++) if (one < 0 || i == one) b[i] *= expl(step * no(g));
      R lo = b[0], hi = b[0]; for (R x : b) { lo = min(lo, x); hi = max(hi, x); }
      if (hi / lo > 1e3L) continue;
      R h = value(n, k, b, &s0); vals++; low = min(low, s0);
      if (h < f) { f = h; a = b; step *= 1.3; if (step > 2) step = 2; } else { step *= 0.93; if (step < 1e-3) step = 1e-3; }
    }
    if (f < best) { best = f; ba = a; }
    done++;
  }
  printf("n=%d mode %d  smallest value = %.12Lg   smallest coefficient = %.3Lg   at l=1, others", n, k, best, low);
  for (int i = 1; i < n; i++) printf(" %.5Lg", ba[i] / ba[0]);
  printf("   restarts %d, values %ld\n", done, vals);
}
