// Merging regions on the torus with n^d cells: every adjacent pair of regions merges at rate 1.
// usage: neighbour-mass d n seed tmax step
// At the times step, 2 step, ... it prints
//   #med d n seed t (size of the region of the median cell) (regions) (adjacent pairs) (share of the largest region) chi S
// with chi = sum |A|^2 / N and S = sum of |A||B| over ordered adjacent pairs / N, N = n^d,
// and then, for each k with regions of 2^k to 2^(k+1)-1 cells, a line
//   d n seed t k (number of these regions) c:(cells in such regions with c neighbours of at least 2^k cells) ...
// where c is rounded down to four binary digits from 16 on.
// About 90 bytes per cell for d = 3. n = 512 takes about 12 GB and 20 minutes.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <utility>
#include <vector>
#include <algorithm>
using namespace std;
typedef uint32_t u32;
typedef uint64_t u64;
static const u32 EMPTY = 0xffffffffu, TOMB = 0xfffffffeu;
static const u32 SMALL = 24;  // up to this capacity a plain list, above it a hash table

struct Set {  // set of region numbers
    u32* p;
    u32 deg, cap, used;  // used: filled places of the table, removed ones included
    bool own;
};

static inline u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16; return x; }

static void rebuild(Set& s, u32 cap) {  // new capacity, a power of two above SMALL, or at most SMALL
    u32* q = (u32*)malloc(sizeof(u32) * cap);
    if (!q) { fprintf(stderr, "out of memory\n"); exit(4); }
    bool hashed = s.cap > SMALL, tohash = cap > SMALL;
    if (tohash) for (u32 i = 0; i < cap; i++) q[i] = EMPTY;
    u32 m = 0, end = hashed ? s.cap : s.deg;
    for (u32 i = 0; i < end; i++) {
        u32 v = s.p[i];
        if (hashed && v >= TOMB) continue;
        if (tohash) {
            u32 h = mix(v) & (cap - 1);
            while (q[h] != EMPTY) h = (h + 1) & (cap - 1);
            q[h] = v;
        } else q[m] = v;
        m++;
    }
    if (s.own) free(s.p);
    s.p = q; s.cap = cap; s.used = m; s.own = true;
    if (m != s.deg) { fprintf(stderr, "count is wrong\n"); exit(5); }
}

static bool has(const Set& s, u32 v) {
    if (s.cap <= SMALL) {
        for (u32 i = 0; i < s.deg; i++) if (s.p[i] == v) return true;
        return false;
    }
    u32 h = mix(v) & (s.cap - 1);
    while (s.p[h] != EMPTY) { if (s.p[h] == v) return true; h = (h + 1) & (s.cap - 1); }
    return false;
}

static void insertNew(Set& s, u32 v) {  // v is not in s
    if (s.cap <= SMALL) {
        if (s.deg == s.cap) rebuild(s, s.cap < 12 ? 12 : s.cap < SMALL ? SMALL : 64);
        if (s.cap <= SMALL) { s.p[s.deg++] = v; s.used = s.deg; return; }
    }
    if ((s.used + 1) * 10ull > s.cap * 7ull) {
        u32 cap = 64;
        while (cap < s.deg * 3ull) cap *= 2;
        rebuild(s, cap);
    }
    u32 h = mix(v) & (s.cap - 1);
    while (s.p[h] < TOMB) h = (h + 1) & (s.cap - 1);
    if (s.p[h] == EMPTY) s.used++;
    s.p[h] = v;
    s.deg++;
}

static void eraseOld(Set& s, u32 v) {  // v is in s
    if (s.cap <= SMALL) {
        for (u32 i = 0; i < s.deg; i++)
            if (s.p[i] == v) { s.p[i] = s.p[--s.deg]; s.used = s.deg; return; }
    } else {
        u32 h = mix(v) & (s.cap - 1);
        while (s.p[h] != EMPTY) {
            if (s.p[h] == v) {
                s.p[h] = TOMB;
                s.deg--;
                if (s.cap > 64 && s.deg * 8ull < s.cap) {
                    u32 cap = 64;
                    while (cap < s.deg * 3ull) cap *= 2;
                    rebuild(s, cap);
                }
                return;
            }
            h = (h + 1) & (s.cap - 1);
        }
    }
    fprintf(stderr, "erase: not found\n");
    exit(6);
}

int main(int argc, char** argv) {
    if (argc < 6) return 2;
    int d = atoi(argv[1]), n = atoi(argv[2]);
    u64 seed = strtoull(argv[3], nullptr, 10);
    double tmax = atof(argv[4]), step = atof(argv[5]);
    mt19937_64 rng(seed * 1000033ULL + 104729ULL * d + n);
    exponential_distribution<double> expo(1.0);
    u64 N = 1;
    for (int i = 0; i < d; i++) N *= n;
    if (n < 3 || 2 * d > (int)SMALL || N > 2000000000ULL) return 3;
    vector<u32> arena(N * 2 * d);
    vector<Set> nb(N);
    vector<u32> size(N, 1), pos(N);
    vector<vector<u32>> bucket(33);  // regions by the binary length of the number of neighbours
    auto level = [](u32 g) { return 31 - __builtin_clz(g); };
    for (u64 a = 0; a < N; a++) {
        u32* p = &arena[a * 2 * d];
        u64 st = 1;
        for (int i = 0; i < d; i++) {
            u64 x = a / st % n;
            p[2 * i] = (u32)(a - x * st + (x + 1) % n * st);
            p[2 * i + 1] = (u32)(a - x * st + (x + n - 1) % n * st);
            st *= n;
        }
        nb[a] = {p, (u32)(2 * d), (u32)(2 * d), (u32)(2 * d), false};
    }
    {
        auto& v = bucket[level(2 * d)];
        v.resize(N);
        for (u64 a = 0; a < N; a++) { v[a] = (u32)a; pos[a] = (u32)a; }
    }
    auto leave = [&](u32 a, u32 g) {
        if (!g) return;
        auto& v = bucket[level(g)];
        u32 last = v.back();
        v[pos[a]] = last;
        pos[last] = pos[a];
        v.pop_back();
    };
    auto enter = [&](u32 a, u32 g) {
        if (!g) return;
        auto& v = bucket[level(g)];
        pos[a] = (u32)v.size();
        v.push_back(a);
    };
    auto moved = [&](u32 a, u32 before) {
        u32 now = nb[a].deg;
        if (before && now && level(before) == level(now)) return;
        leave(a, before);
        enter(a, now);
    };
    u64 ends = N * 2 * d, regions = N;  // ends: twice the number of adjacent pairs
    double t = 0;
    int next = 1;
    while (true) {
        double dt = ends ? expo(rng) / (0.5 * (double)ends) : 1e9;
        while (t + dt > next * step) {
            if (next * step > tmax + 1e-9) return 0;
            vector<map<u64, double>> lev(40);
            vector<u64> cnt(40, 0);
            map<u32, double> bysize;
            u32 largest = 0;
            double chi = 0, S = 0;
            for (u64 a = 0; a < N; a++)
                if (size[a]) {
                    int k = level(size[a]);
                    const Set& s = nb[a];
                    u64 c = 0, mass = 0;
                    u32 end = s.cap > SMALL ? s.cap : s.deg;
                    for (u32 i = 0; i < end; i++)
                        if (s.p[i] < TOMB) { c += size[s.p[i]] >= (1u << k); mass += size[s.p[i]]; }
                    if (c >= 16) { int sh = 60 - __builtin_clzll(c); c = (c >> sh) << sh; }
                    lev[k][c] += size[a];
                    cnt[k]++;
                    chi += (double)size[a] * size[a];
                    S += (double)size[a] * mass;
                    bysize[size[a]] += size[a];
                    largest = max(largest, size[a]);
                }
            double run = 0;
            u32 med = 0;
            for (auto& q : bysize) { run += q.second; if (run >= N * 0.5) { med = q.first; break; } }
            printf("#med %d %d %llu %.3f %u %llu %llu %.5f %.8g %.8g\n", d, n, (unsigned long long)seed, next * step, med,
                   (unsigned long long)regions, (unsigned long long)(ends / 2), (double)largest / N, chi / N, S / N);
            for (int k = 0; k < 40; k++) {
                if (!cnt[k]) continue;
                printf("%d %d %llu %.3f %d %llu", d, n, (unsigned long long)seed, next * step, k, (unsigned long long)cnt[k]);
                for (auto& q : lev[k]) printf(" %llu:%.0f", (unsigned long long)q.first, q.second);
                printf("\n");
            }
            fflush(stdout);
            next++;
        }
        t += dt;
        // a random ordered pair of neighbours: first a region with weight = number of neighbours
        double total = 0;
        for (int b = 0; b < 32; b++) total += (double)bucket[b].size() * ldexp(2.0, b);
        u32 a;
        while (true) {
            double r = (double)(rng() >> 11) * 0x1p-53 * total;
            int b = 0;
            while (b < 31 && r >= (double)bucket[b].size() * ldexp(2.0, b)) { r -= (double)bucket[b].size() * ldexp(2.0, b); b++; }
            if (bucket[b].empty()) continue;
            a = bucket[b][rng() % bucket[b].size()];
            if ((rng() >> (63 - b)) < nb[a].deg) break;  // deg is between 2^b and 2^(b+1)-1
        }
        u32 b;
        {
            const Set& s = nb[a];
            u32 end = s.cap > SMALL ? s.cap : s.deg;
            do b = s.p[rng() % end]; while (b >= TOMB);
        }
        if (nb[a].deg > nb[b].deg) swap(a, b);  // a joins b
        u32 ga = nb[a].deg, gb = nb[b].deg;
        u64 before = (u64)ga + gb;
        eraseOld(nb[b], a);
        Set& s = nb[a];
        u32 end = s.cap > SMALL ? s.cap : s.deg;
        u64 lost = 0;
        for (u32 i = 0; i < end; i++) {
            u32 c = s.p[i];
            if (c >= TOMB || c == b) continue;
            u32 gc = nb[c].deg;
            eraseOld(nb[c], a);
            if (has(nb[c], b)) lost++;
            else { insertNew(nb[c], b); insertNew(nb[b], c); }
            moved(c, gc);
        }
        leave(a, ga);
        if (s.own) free(s.p);
        s = {nullptr, 0, 0, 0, false};
        moved(b, gb);
        ends = ends - before - lost + nb[b].deg;
        size[b] += size[a];
        size[a] = 0;
        regions--;
    }
}
