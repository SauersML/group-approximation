// Merging regions on the n x n torus: every adjacent pair merges at rate 1.
// usage: torus n seed ; prints at fixed times: number of regions per cell,
// mean area of the region of a random cell, share of the largest region.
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
    int n = atoi(argv[1]);
    uint64_t seed = strtoull(argv[2], nullptr, 10);
    mt19937_64 rng(seed * 1000003ULL + n);
    exponential_distribution<double> expo(1.0);
    int64_t N = (int64_t)n * n;
    vector<unordered_map<int, int>> nb(N);  // neighbour -> index in pairs
    vector<pair<int, int>> pairs;
    vector<int64_t> area(N, 1);
    vector<char> alive(N, 1);
    pairs.reserve(2 * N);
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
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            int a = i * n + j;
            add(a, i * n + (j + 1) % n);
            add(a, ((i + 1) % n) * n + j);
        }
    vector<double> times = {0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0};
    size_t next = 0;
    double t = 0;
    int64_t regions = N;
    while (next < times.size()) {
        double dt = pairs.empty() ? 1e9 : expo(rng) / (double)pairs.size();
        while (next < times.size() && t + dt > times[next]) {
            double s2 = 0;
            int64_t big = 0;
            size_t maxdeg = 0;
            for (int64_t a = 0; a < N; a++)
                if (alive[a]) {
                    s2 += (double)area[a] * (double)area[a];
                    if (area[a] > big) big = area[a];
                    if (nb[a].size() > maxdeg) maxdeg = nb[a].size();
                }
            printf("n %d seed %llu t %.2f D %.6f pairs/region %.3f S %.2f S/N %.5f largest %.5f maxdeg %zu\n",
                   n, (unsigned long long)seed, times[next], (double)regions / N,
                   (double)pairs.size() / regions, s2 / N, s2 / N / N, (double)big / N, maxdeg);
            fflush(stdout);
            next++;
        }
        t += dt;
        if (pairs.empty()) break;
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
        area[b] += area[a];
        alive[a] = 0;
        regions--;
    }
}
