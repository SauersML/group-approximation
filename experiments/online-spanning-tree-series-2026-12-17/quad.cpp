// High order power series of the limit cost G; see exact.py for the equation.
// Monomials x^k are partitions of weight <= W; products are found by an
// additive 64-bit key.  Long double.  Usage: series W
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <random>
#include <vector>
#include <omp.h>
#include <quadmath.h>
typedef __float128 R;
typedef uint64_t U;
int W;
std::vector<U> key;
std::vector<int> wt, dg;
std::vector<std::vector<std::pair<int, int>>> part;  // (size, multiplicity)
std::vector<U> r;
std::vector<std::pair<U, int>> tab;
U mask;
void put(U k, int v) {
    U h = (k * 0x9E3779B97F4A7C15ull) >> 20 & mask;
    while (tab[h].second >= 0) h = (h + 1) & mask;
    tab[h] = {k, v};
}
inline int get(U k) {
    U h = (k * 0x9E3779B97F4A7C15ull) >> 20 & mask;
    while (tab[h].first != k || tab[h].second < 0) {
        if (tab[h].second < 0) return -1;
        h = (h + 1) & mask;
    }
    return tab[h].second;
}
struct T { U k; R c; };
typedef std::vector<std::vector<std::vector<T>>> Buck;  // [degree][weight]
int main(int argc, char** argv) {
    W = atoi(argv[1]);
    std::mt19937_64 rng(12345);
    r.resize(W + 1);
    for (auto& v : r) v = rng();
    std::vector<std::pair<int, int>> cur;
    std::function<void(int, int, U, int)> rec = [&](int maxp, int w, U k, int d) {
        if (d) { key.push_back(k); wt.push_back(w); dg.push_back(d); part.push_back(cur); }
        for (int p = maxp; p >= 1; p--)
            for (int m = 1; w + p * m <= W; m++) {
                cur.push_back({p, m});
                rec(p - 1, w + p * m, k + (U)m * r[p], d + m);
                cur.pop_back();
            }
    };
    rec(W, 0, 0, 0);
    size_t N = key.size();
    U sz = 1; while (sz < 4 * N) sz <<= 1;
    mask = sz - 1; tab.assign(sz, {0, -1});
    for (size_t i = 0; i < N; i++) put(key[i], i);
    fprintf(stderr, "partitions %zu\n", N);
    std::vector<R> g(N, 0);
    std::vector<std::vector<int>> bydeg(W + 1);
    for (size_t i = 0; i < N; i++) bydeg[dg[i]].push_back(i);
    // b[k][d][w]: terms of dG_d/dx_k that come from weight w in G
    std::vector<Buck> b(W + 1, Buck(W + 1, std::vector<std::vector<T>>(W + 1)));
    Buck mm(W + 1, std::vector<std::vector<T>>(W + 1));
    R sum = 0;
    int nt = omp_get_max_threads();
    for (int n = 1; n <= W; n++) {
        std::vector<std::vector<R>> out(nt, std::vector<R>(n > 1 ? N : 0, 0));
        if (n > 1) {
#pragma omp parallel for schedule(dynamic, 1)
            for (int k = 0; k <= W; k++) {
                auto& o = out[omp_get_thread_num()];
                if (k == 0) {
                    for (int a = 1; a < n; a++)
                        for (int u = a; u <= W; u++)
                            for (int v = n - a; u + v <= W; v++)
                                for (auto& s : mm[a][u]) for (auto& t : mm[n - a][v])
                                    o[get(s.k + t.k)] += s.c * t.c / 2;
                    continue;
                }
                for (int a = 2; a < n; a++) {
                    int e = n + 1 - a;
                    for (int u = k; u <= W; u++)
                        for (int v = k; u + v - k <= W; v++)
                            for (auto& s : b[k][a][u]) for (auto& t : b[k][e][v])
                                o[get(s.k + t.k + r[k])] += s.c * t.c * k / 2;
                }
                if (k < 2) continue;
                for (int a = 1; a < n; a++) {
                    int e = n - a;
                    for (int u = k; u <= W; u++) {
                        if (b[k][a][u].empty()) continue;
                        for (int v = k; u + v - k <= W; v++)
                            for (auto& s : b[k][a][u]) for (auto& t : b[k][e][v]) {
                                R c = s.c * t.c / 4; U q = s.k + t.k;
                                for (int i = 1; i < k; i++)
                                    o[get(q + r[i] + r[k - i])] += c * i * (k - i);
                            }
                        for (int i = 1; i < k; i++)
                            for (int v = i; u + v - i <= W; v++)
                                for (auto& t : b[i][e][v]) {
                                    U q = t.k + r[i] + r[k - i]; R c = t.c * i * (k - i);
                                    for (auto& s : b[k][a][u]) o[get(q + s.k)] -= c * s.c;
                                }
                    }
                }
            }
        }
        size_t pos = 0; R worst = 0;
        for (int i : bydeg[n]) {
            if (n == 1) g[i] = (R)2 / part[i][0].first;
            else {
                R s = 0;
                for (auto& o : out) s += o[i];
                g[i] = -s / (2 * n - 1);
                if (g[i] > 0) { pos++; worst = std::max(worst, g[i]); }
            }
            mm[n][wt[i]].push_back({key[i], g[i] * wt[i]});
            for (auto& pm : part[i])
                b[pm.first][n][wt[i]].push_back({key[i] - r[pm.first], g[i] * pm.second});
        }
        R c = g[get((U)n * r[1])];
        sum += c;
        char p1[64], p2[64];
        quadmath_snprintf(p1, 64, "%.30Qf", c);
        quadmath_snprintf(p2, 64, "%.30Qf", sum);
        printf("%d %s %s positive %zu of %zu max %.3e\n", n, p1, p2, pos, bydeg[n].size(), (double)worst);
        fflush(stdout);
    }
}
