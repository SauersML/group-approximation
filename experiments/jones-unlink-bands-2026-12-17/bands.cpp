// bands N DEPTH SECONDS : links L = closure(beta) such that closure(beta s_1^{+-1}) is the unknot by construction,
// beta = g (s_1^{e_1} ... s_{N-1}^{e_{N-1}}) g^-1 s_1^{-+1}. Reports L with the Jones polynomial of the two-component unlink.
// Jones: Temperley-Lieb cell modules, evaluated at two random points of a prime field. Alexander: reduced Burau at a random point.
// A hit with nonzero Alexander value is certainly not the unlink. A hit with value zero is undecided here.
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
typedef uint64_t u64;
static const u64 P = 2305843009213693951ULL; // 2^61 - 1
static inline u64 mul(u64 a, u64 b) { __uint128_t z = (__uint128_t)a * b; u64 r = (u64)(z & P) + (u64)(z >> 61); return r >= P ? r - P : r; }
static inline u64 add(u64 a, u64 b) { u64 r = a + b; return r >= P ? r - P : r; }
static inline u64 neg(u64 a) { return a ? P - a : 0; }
static u64 pw(u64 a, u64 e) { u64 r = 1; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
static u64 inv(u64 a) { return pw(a, P - 2); }
static u64 ipw(u64 a, int e) { return e >= 0 ? pw(a, e) : pw(inv(a), -e); }

struct Mat { int n = 0; std::vector<u64> a; Mat() {} Mat(int k) : n(k), a(k * k, 0) {} };
static Mat times(const Mat& x, const Mat& y) {
  Mat z(x.n); int n = x.n;
  for (int i = 0; i < n; i++) for (int k = 0; k < n; k++) { u64 v = x.a[i * n + k]; if (v) for (int j = 0; j < n; j++) z.a[i * n + j] = add(z.a[i * n + j], mul(v, y.a[k * n + j])); }
  return z;
}
static u64 trprod(const Mat& x, const Mat& y) { u64 t = 0; int n = x.n; for (int i = 0; i < n; i++) for (int k = 0; k < n; k++) t = add(t, mul(x.a[i * n + k], y.a[k * n + i])); return t; }

int N;
typedef std::vector<int> Link; // partner of each point, -1 for a defect
static void states(Link& cur, int pos, std::vector<int>& open, bool defect, int arcs, std::vector<Link>& out) {
  if (pos == N) { if (open.empty() && arcs == 0) out.push_back(cur); return; }
  if (open.empty()) { cur[pos] = -1; states(cur, pos + 1, open, true, arcs, out); }
  if (arcs > 0) { open.push_back(pos); states(cur, pos + 1, open, defect, arcs - 1, out); open.pop_back(); }
  if (!open.empty()) { int q = open.back(); open.pop_back(); int sp = cur[pos], sq = cur[q]; cur[pos] = q; cur[q] = pos; states(cur, pos + 1, open, defect, arcs, out); cur[pos] = sp; cur[q] = sq; open.push_back(q); }
}
struct Rep { std::vector<std::vector<Mat>> s[2]; std::vector<u64> w; u64 d, m3; }; // s[sign][module][i]
static Rep build(u64 A) {
  Rep r; u64 B = inv(A), d = neg(add(mul(A, A), mul(B, B))); r.d = d; r.m3 = neg(mul(A, mul(A, A)));
  std::vector<u64> del(N + 1); del[0] = 1; del[1] = d; for (int m = 2; m <= N; m++) del[m] = add(mul(d, del[m - 1]), neg(del[m - 2]));
  for (int k = 0; 2 * k <= N; k++) {
    std::vector<Link> st; Link c(N, -1); std::vector<int> o; states(c, 0, o, false, k, st);
    std::map<Link, int> id; for (size_t i = 0; i < st.size(); i++) id[st[i]] = i;
    int n = st.size(); std::vector<Mat> pos, ne;
    for (int i = 0; i + 1 < N; i++) {
      Mat e(n);
      for (int j = 0; j < n; j++) {
        Link l = st[j]; u64 v = 1; int a = l[i], b = l[i + 1];
        if (a == i + 1) v = d;
        else if (a < 0 && b < 0) continue;
        else { if (a >= 0) l[a] = b; if (b >= 0) l[b] = a; l[i] = i + 1; l[i + 1] = i; }
        e.a[id.at(l) * n + j] = v;
      }
      Mat p(n), q(n);
      for (int x = 0; x < n * n; x++) { p.a[x] = mul(B, e.a[x]); q.a[x] = mul(A, e.a[x]); }
      for (int x = 0; x < n; x++) { p.a[x * n + x] = add(p.a[x * n + x], A); q.a[x * n + x] = add(q.a[x * n + x], B); }
      pos.push_back(p); ne.push_back(q);
    }
    r.s[0].push_back(pos); r.s[1].push_back(ne); r.w.push_back(del[N - 2 * k]);
  }
  return r;
}
static std::vector<Mat> burau[2];
static void buildBurau(u64 t) {
  int n = N - 1; u64 ti = inv(t);
  for (int i = 0; i < n; i++) {
    Mat p(n), q(n);
    for (int x = 0; x < n; x++) p.a[x * n + x] = q.a[x * n + x] = 1;
    p.a[i * n + i] = neg(t); q.a[i * n + i] = neg(ti);
    if (i > 0) { p.a[i * n + i - 1] = t; q.a[i * n + i - 1] = 1; }
    if (i + 1 < n) { p.a[i * n + i + 1] = 1; q.a[i * n + i + 1] = ti; }
    burau[0].push_back(p); burau[1].push_back(q);
  }
}
static u64 alex(const Mat& b) { // det(1 - b)
  int n = b.n; std::vector<u64> m(n * n); for (int i = 0; i < n * n; i++) m[i] = neg(b.a[i]); for (int i = 0; i < n; i++) m[i * n + i] = add(m[i * n + i], 1);
  u64 det = 1;
  for (int c = 0; c < n; c++) {
    int r = c; while (r < n && !m[r * n + c]) r++; if (r == n) return 0;
    if (r != c) { for (int j = 0; j < n; j++) std::swap(m[r * n + j], m[c * n + j]); det = neg(det); }
    det = mul(det, m[c * n + c]); u64 iv = inv(m[c * n + c]);
    for (int i = c + 1; i < n; i++) { u64 f = mul(m[i * n + c], iv); if (f) for (int j = c; j < n; j++) m[i * n + j] = add(m[i * n + j], neg(mul(f, m[c * n + j]))); }
  }
  return det;
}
static Rep R[2];
// colourings by a conjugacy class C: tuples in C^N fixed by the Hurwitz action of the braid; the two-component unlink has |C|^2
struct Class { std::string name; int n; std::vector<int> up, down; }; // up[a*n+b] = b^-1 a b, down[a*n+b] = b a b^-1
static std::vector<Class> classes;
static void addClass(const std::string& name, int deg, std::vector<std::vector<int>> gens, std::vector<int> x) {
  auto con = [&](const std::vector<int>& a, const std::vector<int>& b) { std::vector<int> r(deg); for (int i = 0; i < deg; i++) r[b[i]] = b[a[i]]; return r; };
  std::vector<std::vector<int>> c{x}; std::map<std::vector<int>, int> id{{x, 0}};
  for (size_t i = 0; i < c.size(); i++) for (auto& g : gens) { auto y = con(c[i], g); if (!id.count(y)) { id[y] = c.size(); c.push_back(y); } }
  Class k; k.name = name; k.n = c.size(); k.up.assign(k.n * k.n, 0); k.down = k.up;
  for (int a = 0; a < k.n; a++) for (int b = 0; b < k.n; b++) { int z = id.at(con(c[a], c[b])); k.up[a * k.n + b] = z; k.down[z * k.n + b] = a; }
  classes.push_back(k);
}
static long colourings(const Class& c, const std::vector<int>& w) {
  long tot = 1, fix = 0; for (int i = 0; i < N; i++) tot *= c.n;
  int v[16], u[16];
  for (long m = 0; m < tot; m++) {
    long q = m; for (int i = 0; i < N; i++) { v[i] = u[i] = q % c.n; q /= c.n; }
    for (int l : w) { int i = abs(l) - 1, a = u[i], b = u[i + 1]; if (l > 0) { u[i] = b; u[i + 1] = c.up[a * c.n + b]; } else { u[i + 1] = a; u[i] = c.down[b * c.n + a]; } }
    bool ok = true; for (int i = 0; i < N && ok; i++) ok = u[i] == v[i]; fix += ok;
  }
  return fix;
}
static std::vector<int> braid(const std::vector<int>& g, int e, int s) {
  std::vector<int> w(g.rbegin(), g.rend()); for (int i = 0; i + 1 < N; i++) w.push_back(e >> i & 1 ? -(i + 1) : i + 1);
  for (int x : g) w.push_back(-x); if (s < 2) w.push_back(s ? -1 : 1); return w;
}
static std::string notUnlink(const std::vector<int>& w) {
  for (auto& c : classes) { double z = 1; for (int i = 0; i < N; i++) z *= c.n; if (z > 25000) continue; long f = colourings(c, w); if (f != (long)c.n * c.n) return c.name + " " + std::to_string(f); }
  return "";
}
struct Node { std::vector<Mat> m[2]; Mat b; };
static Node conj(const Node& x, int i, int s) {
  Node y; for (int v = 0; v < 2; v++) for (size_t k = 0; k < x.m[v].size(); k++) y.m[v].push_back(times(times(R[v].s[s][k][i], x.m[v][k]), R[v].s[1 - s][k][i]));
  y.b = times(times(burau[s][i], x.b), burau[1 - s][i]); return y;
}
static u64 closureTimes(const Node& x, int v, int i, int s) { u64 t = 0; for (size_t k = 0; k < x.m[v].size(); k++) t = add(t, mul(R[v].w[k], trprod(x.m[v][k], R[v].s[s][k][i]))); return t; }
static u64 closure(const Node& x, int v) { u64 t = 0; for (size_t k = 0; k < x.m[v].size(); k++) { u64 q = 0; int n = x.m[v][k].n; for (int i = 0; i < n; i++) q = add(q, x.m[v][k].a[i * n + i]); t = add(t, mul(R[v].w[k], q)); } return t; }

int DEPTH; double LIMIT; std::chrono::steady_clock::time_point T0;
struct Stat { u64 tested = 0, hits = 0, certain = 0; bool cut = false; std::vector<std::string> sure, maybe; };
static std::string word(const std::vector<int>& g, int e, int s) {
  std::string o = "g="; for (int x : g) o += std::to_string(x) + ","; o += " e="; for (int i = 0; i + 1 < N; i++) o += (e >> i & 1) ? '-' : '+'; o += std::string(" last=") + (s ? "-1" : "+1"); return o;
}
static void test(const Node& x, const std::vector<int>& g, int e, int wr, Stat& S) {
  for (int s = 0; s < 2; s++) {
    int w = wr + (s ? -1 : 1); bool ok = true;
    for (int v = 0; v < 2 && ok; v++) ok = closureTimes(x, v, 0, s) == mul(ipw(R[v].m3, w), mul(R[v].d, R[v].d));
    S.tested++; if (!ok) continue;
    S.hits++; u64 a = alex(times(x.b, burau[s][0]));
    if (a) { S.certain++; if (S.sure.size() < 40) S.sure.push_back(word(g, e, s) + " Alexander"); continue; }
    std::string f = notUnlink(braid(g, e, s));
    if (!f.empty()) { S.certain++; if (S.sure.size() < 40) S.sure.push_back(word(g, e, s) + " " + f); } else if (S.maybe.size() < 12) S.maybe.push_back(word(g, e, s));
  }
}
static void dfs(const Node& x, std::vector<int>& g, int e, int wr, Stat& S) {
  if ((S.tested & 1023) == 0 && std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count() > LIMIT) S.cut = true;
  if (S.cut) return;
  test(x, g, e, wr, S);
  if ((int)g.size() == DEPTH) return;
  for (int i = 0; i + 1 < N; i++) for (int s = 0; s < 2; s++) {
    int l = s ? -(i + 1) : i + 1; if (!g.empty() && (g.back() == -l || (abs(abs(g.back()) - abs(l)) > 1 && abs(l) < abs(g.back())))) continue;
    g.push_back(l); dfs(conj(x, i, s), g, e, wr, S); g.pop_back();
  }
}
int main(int c, char** v) {
  N = c > 1 ? atoi(v[1]) : 4; DEPTH = c > 2 ? atoi(v[2]) : 6; LIMIT = c > 3 ? atof(v[3]) : 60; T0 = std::chrono::steady_clock::now();
  std::mt19937_64 rng(20261217); R[0] = build(rng() % (P - 2) + 2); R[1] = build(rng() % (P - 2) + 2); buildBurau(rng() % (P - 2) + 2);
  auto unit = [&]() { Node x; for (int q = 0; q < 2; q++) for (auto& md : R[q].s[0]) { Mat m(md[0].n); for (int i = 0; i < m.n; i++) m.a[i * m.n + i] = 1; x.m[q].push_back(m); } x.b = Mat(N - 1); for (int i = 0; i + 1 < N; i++) x.b.a[i * (N - 1) + i] = 1; return x; };
  auto right = [&](Node x, int i, int s) { for (int q = 0; q < 2; q++) for (size_t k = 0; k < x.m[q].size(); k++) x.m[q][k] = times(x.m[q][k], R[q].s[s][k][i]); x.b = times(x.b, burau[s][i]); return x; };
  bool good = true; // relations, the unlink of N components, unknots
  for (int q = 0; q < 2; q++) good &= closure(unit(), q) == pw(R[q].d, N);
  for (int i = 0; i + 2 < N; i++) { Node a = right(right(right(unit(), i, 0), i + 1, 0), i, 0), b = right(right(right(unit(), i + 1, 0), i, 0), i + 1, 0); for (int q = 0; q < 2; q++) for (size_t k = 0; k < a.m[q].size(); k++) good &= a.m[q][k].a == b.m[q][k].a; good &= a.b.a == b.b.a; }
  for (int i = 0; i + 1 < N; i++) { Node a = right(right(unit(), i, 0), i, 1), u = unit(); for (int q = 0; q < 2; q++) for (size_t k = 0; k < a.m[q].size(); k++) good &= a.m[q][k].a == u.m[q][k].a; good &= a.b.a == u.b.a; }
  std::vector<Node> start; std::vector<int> wr;
  for (int e = 0; e < (1 << (N - 1)); e++) { Node x = unit(); int w = 0; for (int i = 0; i + 1 < N; i++) { int s = e >> i & 1; x = right(x, i, s); w += s ? -1 : 1; } start.push_back(x); wr.push_back(w); for (int q = 0; q < 2; q++) good &= closure(x, q) == mul(ipw(R[q].m3, w), R[q].d); good &= alex(x.b) != 0; }
  addClass("S4-transpositions", 4, {{1, 0, 2, 3}, {1, 2, 3, 0}}, {1, 0, 2, 3});
  addClass("S4-4-cycles", 4, {{1, 0, 2, 3}, {1, 2, 3, 0}}, {1, 2, 3, 0});
  addClass("A5-5-cycles", 5, {{1, 2, 0, 3, 4}, {1, 2, 3, 4, 0}}, {1, 2, 3, 4, 0});
  addClass("S5-transpositions", 5, {{1, 0, 2, 3, 4}, {1, 2, 3, 4, 0}}, {1, 0, 2, 3, 4});
  good &= classes[0].n == 6 && classes[1].n == 6 && classes[2].n == 12 && classes[3].n == 10;
  for (auto& k : classes) { // unknots have |C| colourings, the trivial braid |C|^N, and the trefoil must be seen by one class
    if (k.n > 6 && N > 4) continue;
    long all = 1; for (int i = 0; i < N; i++) all *= k.n; good &= colourings(k, {}) == all;
    for (int e = 0; e < (1 << (N - 1)); e++) good &= colourings(k, braid({1, 2, -1}, e, 2)) == k.n;
  }
  { std::vector<int> w{1, 1, 1}; for (int i = 2; i < N; i++) w.push_back(i); good &= colourings(classes[0], w) > classes[0].n; }
  printf("strands %d, depth %d, self-test %s\n", N, DEPTH, good ? "passed" : "FAILED"); if (!good) return 1;
  struct Job { int e, l; }; std::vector<Job> jobs; for (int e = 0; e < (1 << (N - 1)); e++) for (int l = 0; l < 2 * (N - 1); l++) jobs.push_back({e, l});
  Stat A; for (size_t e = 0; e < start.size(); e++) { std::vector<int> g; test(start[e], g, e, wr[e], A); }
#pragma omp parallel for schedule(dynamic)
  for (size_t j = 0; j < jobs.size(); j++) {
    Stat S; int i = jobs[j].l / 2, s = jobs[j].l % 2; std::vector<int> g{s ? -(i + 1) : i + 1};
    if (DEPTH > 0) dfs(conj(start[jobs[j].e], i, s), g, jobs[j].e, wr[jobs[j].e], S);
#pragma omp critical
    { A.tested += S.tested; A.hits += S.hits; A.certain += S.certain; A.cut |= S.cut; for (auto& t : S.sure) if (A.sure.size() < 60) A.sure.push_back(t); for (auto& t : S.maybe) if (A.maybe.size() < 60) A.maybe.push_back(t); }
  }
  printf("links tested %llu, Jones polynomial of the unlink %llu, of these certainly not the unlink %llu%s\n", (unsigned long long)A.tested, (unsigned long long)A.hits, (unsigned long long)A.certain, A.cut ? " (stopped at the time limit)" : "");
  for (auto& t : A.sure) printf("NOT THE UNLINK %s\n", t.c_str());
  for (auto& t : A.maybe) printf("undecided %s\n", t.c_str());
}
