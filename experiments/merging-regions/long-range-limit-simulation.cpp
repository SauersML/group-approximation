// Coagulation of shapes: the limit of long range for merging regions at rate 1.
// Points of density 1/2^d per volume; two points are neighbours if their difference lies in [-1,1]^d.
// Two clusters with a given displacement touch if they contain neighbours. Each touching pair merges at rate 1 (time s).
// Exact simulation with N points: pick pairs and displacements from a majorant and test contact.
// usage: long-range-limit-simulation d N seed chimax
// prints at chi = 2^(k/2): d N seed s chi D g n/N and the share of accepted trials, where D = d log chi / ds since the last line, g = slope of log D
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <unordered_map>
#include <vector>
#include <algorithm>
using namespace std;
typedef uint64_t u64;
int d; long N;
struct Cl { vector<float> x; vector<float> lo, hi; unordered_map<u64, vector<uint32_t>>* h = nullptr; double w = 0; };
static inline u64 key(const long* c) { u64 k = 1469598103934665603ull; for (int i = 0; i < d; i++) { k ^= (u64)(c[i] + (1l << 30)); k *= 1099511628211ull; k ^= k >> 29; } return k; }
static void build(Cl& A) {
    A.h = new unordered_map<u64, vector<uint32_t>>(); long c[8]; size_t n = A.x.size() / d;
    for (size_t p = 0; p < n; p++) { for (int i = 0; i < d; i++) c[i] = (long)floor(A.x[p * d + i]); (*A.h)[key(c)].push_back(p); }
}
static bool near(const float* p, const double* y) { for (int i = 0; i < d; i++) if (fabs(p[i] - y[i]) > 1) return false; return true; }
static bool touch(Cl& A, Cl& B, const double* u) {  // A at 0, B shifted by u, |A| >= |B|
    size_t a = A.x.size() / d, b = B.x.size() / d; double y[8];
    if (a > 16 && !A.h) build(A);
    int tot = 1; for (int i = 0; i < d; i++) tot *= 3;
    for (size_t q = 0; q < b; q++) {
        bool out = false;
        for (int i = 0; i < d; i++) { y[i] = B.x[q * d + i] + u[i]; if (y[i] < A.lo[i] - 1 || y[i] > A.hi[i] + 1) { out = true; break; } }
        if (out) continue;
        if (!A.h) { for (size_t p = 0; p < a; p++) if (near(&A.x[p * d], y)) return true; continue; }
        long c0[8], c[8]; for (int i = 0; i < d; i++) c0[i] = (long)floor(y[i]);
        if (A.h->count(key(c0))) { const auto& v = (*A.h)[key(c0)]; for (auto p : v) if (near(&A.x[p * d], y)) return true; }
        for (int m = 0; m < tot; m++) {
            int r = m; for (int i = 0; i < d; i++) { c[i] = c0[i] + r % 3 - 1; r /= 3; }
            auto it = A.h->find(key(c)); if (it == A.h->end()) continue;
            for (auto p : it->second) if (near(&A.x[p * d], y)) return true;
        }
    }
    return false;
}
vector<double> F; long top_;
static void add(long i, double v) { for (i++; i <= N; i += i & -i) F[i] += v; }
static long pick(double r) { long p = 0; for (long s = top_; s; s >>= 1) if (p + s <= N && F[p + s] <= r) { p += s; r -= F[p]; } return p < N ? p : N - 1; }
static double rho(const Cl& A) { double m = 0; for (int i = 0; i < d; i++) m = max(m, (double)(A.hi[i] - A.lo[i])); return m / 2 + .5; }
int main(int argc, char** argv) {
    d = atoi(argv[1]); N = atol(argv[2]); mt19937_64 g(atol(argv[3])); double chimax = atof(argv[4]);
    uniform_real_distribution<double> U(0, 1); exponential_distribution<double> E(1);
    vector<Cl> C(N); vector<uint32_t> live(N), pos(N); F.assign(N + 1, 0); top_ = 1; while (top_ * 2 <= N) top_ *= 2;
    double W = 0, m2 = N, s = 0, V = N * pow(2., d);
    for (long i = 0; i < N; i++) { C[i].x.assign(d, 0.f); C[i].lo.assign(d, 0.f); C[i].hi.assign(d, 0.f); C[i].w = pow(.5, d); W += C[i].w; add(i, C[i].w); live[i] = pos[i] = i; }
    long n = N, k = 1; double ls = 0, lchi = 1, lD = 0, llc = 0; u64 tries = 0, acc = 0;
    while (n > 1) {
        // majorant of the total rate: sum over pairs of 2^(d-1) (rho_i^d + rho_j^d) 2^d / V
        s += E(g) / ((n - 1) * W * pow(2., d - 1) * pow(2., d) / V); tries++;
        long i = pick(U(g) * W); if (C[i].x.empty()) continue;
        long j = live[g() % n]; if (i == j) { s -= 0; continue; }
        double ri = rho(C[i]), rj = rho(C[j]), R = ri + rj;
        if (U(g) * pow(2., d - 1) * (pow(ri, d) + pow(rj, d)) > pow(R, d)) continue;
        if (C[i].x.size() < C[j].x.size()) swap(i, j);
        double u[8]; for (int t = 0; t < d; t++) u[t] = (C[i].lo[t] + C[i].hi[t]) / 2 - (C[j].lo[t] + C[j].hi[t]) / 2 + (2 * U(g) - 1) * R;
        if (!touch(C[i], C[j], u)) continue;
        acc++;
        Cl &A = C[i], &B = C[j]; double a = A.x.size() / d, b = B.x.size() / d; m2 += 2 * a * b;
        for (size_t q = 0; q < B.x.size() / d; q++) {
            long c[8]; uint32_t id = A.x.size() / d;
            for (int t = 0; t < d; t++) { float y = B.x[q * d + t] + u[t]; A.x.push_back(y); A.lo[t] = min(A.lo[t], y); A.hi[t] = max(A.hi[t], y); c[t] = (long)floor(y); }
            if (A.h) (*A.h)[key(c)].push_back(id);
        }
        double nw = pow(rho(A), d); add(i, nw - A.w); add(j, -B.w); W += nw - A.w - B.w; A.w = nw; B.w = 0;
        vector<float>().swap(B.x); delete B.h; B.h = nullptr;
        long p = pos[j]; live[p] = live[n - 1]; pos[live[p]] = p; n--;
        double chi = m2 / N;
        if (chi >= pow(2., k / 2.)) {
            double D = log(chi / lchi) / (s - ls), mid = (log(chi) + log(lchi)) / 2;
            printf("%d %ld %s %.5f %.2f D %.4f g %.4f n/N %.5f acc %.4f\n", d, N, argv[3], s, chi, D, lD > 0 ? log(D / lD) / (mid - llc) : 0., n / (double)N, acc / (double)tries); fflush(stdout);
            lD = D; llc = mid; ls = s; lchi = chi; while (chi >= pow(2., k / 2.)) k++;
        }
        if (chi > chimax) break;
    }
}
