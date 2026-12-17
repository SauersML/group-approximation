// Merging regions on the torus with n^d cells: every adjacent pair merges at rate 1.
// usage: torusd d n seed tmax
// At times 0.05, 0.10, ... it prints: regions per cell (D), pairs per region,
// S/N (S = mean size of the region of a random cell, N = number of cells),
// shares of the two largest regions, largest number of neighbours,
// number of regions with at least sqrt(N) cells (big), and among the at most
// 40 largest of these the share of pairs that are adjacent (touch).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    int d = atoi(argv[1]), n = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], nullptr, 10);
    double tmax = atof(argv[4]);
    mt19937_64 rng(seed * 1000003ULL + 7919ULL * d + n);
    exponential_distribution<double> expo(1.0);
    int64_t N = 1;
    for (int i = 0; i < d; i++) N *= n;
    if (N * d > 2000000000LL) return 3;
    vector<unordered_map<int, int>> nb(N);  // neighbour -> index in pairs
    vector<pair<int, int>> pairs;
    vector<int64_t> size(N, 1);
    vector<char> alive(N, 1);
    pairs.reserve(d * N);
    auto add = [&](int a, int b) {
        int k = (int)pairs.size();
        pairs.push_back({a, b});
        nb[a][b] = k;
        nb[b][a] = k;
    };
    auto removePair = [&](int k) {
        int last = (int)pairs.size() - 1;
        if (k != last) {
            pairs[k] = pairs[last];
            nb[pairs[k].first][pairs[k].second] = k;
            nb[pairs[k].second][pairs[k].first] = k;
        }
        pairs.pop_back();
    };
    for (int64_t a = 0; a < N; a++) {
        int64_t step = 1;
        for (int i = 0; i < d; i++) {
            int x = (int)(a / step % n);
            int64_t b = a + ((x + 1) % n - x) * step;
            add((int)a, (int)b);
            step *= n;
        }
    }
    double t = 0, step = 0.05;
    int next = 1;
    int64_t regions = N;
    int64_t root = (int64_t)ceil(sqrt((double)N));
    while (true) {
        double dt = pairs.empty() ? 1e9 : expo(rng) / (double)pairs.size();
        while (t + dt > next * step) {
            if (next * step > tmax + 1e-9) return 0;
            double s2 = 0;
            size_t maxdeg = 0;
            vector<pair<int64_t, int>> big;
            int64_t one = 0, two = 0;
            for (int64_t a = 0; a < N; a++)
                if (alive[a]) {
                    s2 += (double)size[a] * (double)size[a];
                    maxdeg = max(maxdeg, nb[a].size());
                    if (size[a] >= root) big.push_back({size[a], (int)a});
                    if (size[a] > one) { two = one; one = size[a]; }
                    else if (size[a] > two) two = size[a];
                }
            sort(big.rbegin(), big.rend());
            size_t m = min<size_t>(40, big.size());
            int64_t touch = 0;
            for (size_t i = 0; i < m; i++)
                for (size_t j = i + 1; j < m; j++)
                    touch += nb[big[i].second].count(big[j].second);
            printf("d %d n %d seed %llu t %.2f D %.6f pairs/region %.3f S/N %.6f first %.5f second %.5f maxdeg %zu big %zu touch %.3f\n",
                   d, n, (unsigned long long)seed, next * step, (double)regions / N,
                   (double)pairs.size() / regions, s2 / N / N, (double)one / N, (double)two / N, maxdeg,
                   big.size(), m > 1 ? 2.0 * touch / (m * (m - 1.0)) : 0.0);
            fflush(stdout);
            next++;
        }
        t += dt;
        int k = (int)(rng() % pairs.size());
        int a = pairs[k].first, b = pairs[k].second;
        if (nb[a].size() > nb[b].size()) swap(a, b);  // a joins b
        removePair(k);
        nb[a].erase(b);
        nb[b].erase(a);
        while (!nb[a].empty()) {
            auto it = nb[a].begin();
            int c = it->first, q = it->second;
            removePair(q);
            nb[a].erase(c);
            nb[c].erase(a);
            if (!nb[b].count(c)) add(b, c);
        }
        unordered_map<int, int>().swap(nb[a]);
        size[b] += size[a];
        alive[a] = 0;
        regions--;
    }
}
