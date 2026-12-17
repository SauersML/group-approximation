// Exact finite recursion F(pi) = 1/2 sum_e (F(pi)-F(pi+e))^2 over all partitions
// of n; prints C_n = F(1^n) for n = 2..N and Richardson tables in 1/n.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <functional>
#include <random>
#include <unordered_map>
#include <vector>
#include <algorithm>
typedef long double R;
typedef uint64_t U;
int main(int argc, char** argv) {
    int N = atoi(argv[1]);
    std::mt19937_64 rng(777);
    std::vector<U> r(N + 1);
    for (auto& v : r) v = rng();
    std::vector<R> C(N + 1, 0);
    for (int n = 2; n <= N; n++) {
        std::vector<std::vector<std::vector<std::pair<int, int>>>> by(n + 1);
        std::vector<std::pair<int, int>> cur;
        std::function<void(int, int, int)> rec = [&](int maxp, int left, int k) {
            if (!left) { by[k].push_back(cur); return; }
            for (int p = std::min(maxp, left); p >= 1; p--)
                for (int m = 1; m * p <= left; m++) {
                    cur.push_back({p, m}); rec(p - 1, left - m * p, k + m); cur.pop_back();
                }
        };
        rec(n, n, 0);
        std::unordered_map<U, R> prev, now;
        prev[r[n]] = 0;
        long bad = 0;
        for (int k = 2; k <= n; k++) {
            now.clear(); now.reserve(by[k].size() * 2);
            for (auto& P : by[k]) {
                U key = 0; for (auto& a : P) key += (U)a.second * r[a.first];
                R M = 0, S = 0, T = 0, mx = 0;
                for (size_t u = 0; u < P.size(); u++) for (size_t v = u; v < P.size(); v++) {
                    int i = P[u].first, j = P[v].first;
                    R m = u == v ? (R)P[u].second * (P[u].second - 1) / 2 : (R)P[u].second * P[v].second;
                    if (m == 0) continue;
                    m *= i * j;
                    R f = prev.at(key - r[i] - r[j] + r[i + j]);
                    M += m; S += m * f; T += m * f * f; mx = std::max(mx, f);
                }
                R B = S + 1, D = B * B - M * T;
                if (D < 0) { bad++; D = 0; }
                R f = (B + sqrtl(D)) / M;
                if (f < mx) bad++;
                now[key] = f;
            }
            std::swap(prev, now);
        }
        C[n] = prev.begin()->second;
        printf("C_%d %.15Lf bad %ld\n", n, C[n], bad);
        fflush(stdout);
    }
    puts("Richardson in powers of 1/n, step 6");
    int s = 6;
    std::vector<R> A(C);
    for (int q = 1; q <= 6; q++) {
        std::vector<R> B(N + 1, 0);
        for (int n = 8 + q * s; n <= N; n++)
            B[n] = (powl(n, q) * A[n] - powl(n - s, q) * A[n - s]) / (powl(n, q) - powl(n - s, q));
        A = B;
        printf("level %d:", q);
        for (int n = N - 15; n <= N; n += 5) printf(" %.12Lf", A[n]);
        puts("");
    }
}
