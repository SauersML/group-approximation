// Shortest routes in the Gabriel graph and in the relative neighbourhood graph (RNG)
// on a Poisson process of rate 1, with towns added at (0,0) and (r,0).
//
//   g++ -O3 -march=native -std=c++17 routes.cpp -o routes
//   ./routes R RUNS FIRST [WIDTH [STEPS]]   runs number FIRST ... FIRST+RUNS-1, half-width WIDTH*R^(2/3)+20 (default 2)
//   ./routes wide R RUNS FIRST              compares the strip with a box so large that the result is that of the plane
//   ./routes box R RUNS FIRST HALF          the box of the study of 2019: half-height HALF, R/20 beyond each end,
//                                           with the roads along the border that exist only because the box ends there
//   ./routes line N RUNS FIRST              starts from a whole line at distance N instead of from one town
//   ./routes test                           compares with the definitions on small maps
//
// Except with "box", only roads whose empty region lies inside the box are kept (for the RNG: a disc around the region).
// These are roads of the network in the whole plane. Without this rule there are long straight roads along the
// border of the box, and routes are drawn to it.
//
// One line for each run and network:
//   r run net length distance_from_segment distance_from_line clearance_from_border towns_on_route
// and, unless STEPS is 0, the change of the length when the end moves sideways:
//   step r run net d_1 d_2 d_4 ...   d_b = length to the town nearest to (r,b) minus length to (r,0), b <= r^(2/3)
// With "line", V(y) = distance from the towns with 0 <= x < 1 to the town nearest to (N,y):
//   line N run net s_1 s_2 s_4 ...   s_b = mean over y of (V(y+b)-V(y))^2
// With "wide":
//   wide r run net length_in_the_box length_in_the_strip certain
// certain = 1 if the ellipse |x|+|x-(r,0)| <= length lies inside the box with a margin of 13: then no route of the
// plane can be shorter (roads longer than 9 do not occur in practice, their probability is below exp(-60) for each town).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <queue>
#include <random>
#include <vector>

using u32 = uint32_t;
static const u32 RNGBIT = 1u << 31;          // the road belongs to the RNG as well
static const double INF = std::numeric_limits<double>::infinity();
static const double PI = 3.14159265358979323846;
static const double LUNE = 0.86602540378443864676;   // the lune lies in the disc of radius LUNE*|pq| around the middle

struct Near { double d2, x, y; u32 id; };    // position relative to the centre town

struct Box {                                 // -left <= x <= right, |y| <= half
    double left, right, half;
    bool holds(double x, double y, double rad) const { return x - rad >= -left && x + rad <= right && std::fabs(y) + rad <= half; }
};

struct Map {
    int m, H, nx, ny;                        // cells of side 1: x in [-m, nx-m), y in [-H, H)
    std::vector<double> x, y;
    std::vector<u32> cell;                   // first town of each cell
    std::vector<u32> first, adj;             // graph
    u32 a = 0, b = 0;                        // the two ends

    Box box() const { return {double(m), double(nx - m), double(H)}; }

    void towns(int r, int half, int margin, std::mt19937_64 &g) {
        m = margin; H = half; nx = r + 2 * m; ny = 2 * H;
        x.clear(); y.clear();
        size_t cells = size_t(nx) * ny;
        x.reserve(cells + cells / 50 + 100); y.reserve(cells + cells / 50 + 100);
        cell.assign(cells + 1, 0);
        std::uniform_real_distribution<double> U(0.0, 1.0);
        const double e1 = std::exp(-1.0);
        size_t c = 0;
        for (int i = 0; i < nx; i++)
            for (int j = 0; j < ny; j++, c++) {
                cell[c] = u32(x.size());
                double u = U(g), p = e1, s = p;
                int k = 0;
                while (u > s && k < 60) { k++; p /= k; s += p; }
                for (int t = 0; t < k; t++) { double X = i - m + U(g), Y = j - H + U(g); x.push_back(X); y.push_back(Y); }
                if (j == H && i == m) { a = u32(x.size()); x.push_back(0); y.push_back(0); }
                if (j == H && i == m + r) { b = u32(x.size()); x.push_back(r); y.push_back(0); }
            }
        cell[c] = u32(x.size());
    }

    void gather(u32 p, double R, std::vector<Near> &v) const {
        v.clear();
        int i0 = std::max(0, int(std::floor(x[p] - R)) + m), i1 = std::min(nx - 1, int(std::floor(x[p] + R)) + m);
        int j0 = std::max(0, int(std::floor(y[p] - R)) + H), j1 = std::min(ny - 1, int(std::floor(y[p] + R)) + H);
        for (int i = i0; i <= i1; i++) {
            u32 s = cell[size_t(i) * ny + j0], e = cell[size_t(i) * ny + j1 + 1];
            for (u32 q = s; q < e; q++) {
                double dx = x[q] - x[p], dy = y[q] - y[p], d2 = dx * dx + dy * dy;
                if (d2 < R * R && q != p) v.push_back({d2, dx, dy, q});
            }
        }
        std::sort(v.begin(), v.end(), [](const Near &s, const Near &t) { return s.d2 < t.d2; });
    }

    // true if in every direction u the disc with diameter from the town to R*u contains a town:
    // then no road from this town is longer than R, in either network
    static bool closed(const std::vector<Near> &v, double R) {
        const int K = 32;
        static double ux[K], uy[K];
        static bool ready = false;
        if (!ready) { for (int k = 0; k < K; k++) { ux[k] = std::cos(2 * PI * k / K); uy[k] = std::sin(2 * PI * k / K); } ready = true; }
        const double cd = std::cos(PI / K), sd = std::sin(PI / K);
        u32 mask = 0;
        for (const Near &s : v) {
            double t = std::sqrt(s.d2) / R;
            if (t > cd) break;
            double lim = std::sqrt(s.d2) * (t * cd + std::sqrt(1 - t * t) * sd);
            for (int k = 0; k < K; k++) if (s.x * ux[k] + s.y * uy[k] >= lim) mask |= 1u << k;
            if (mask == 0xffffffffu) return true;
        }
        return false;
    }

    void roads(bool border = false) {        // border: keep also the roads whose region leaves the box
        u32 n = u32(x.size());
        const Box B = border ? Box{INF, INF, INF} : box();
        first.assign(size_t(n) + 1, 0);
        adj.clear(); adj.reserve(size_t(n) * 4 + size_t(n) / 10 + 100);
        std::vector<Near> v;
        for (u32 p = 0; p < n; p++) {
            first[p] = u32(adj.size());
            for (double R : {3.0, 5.0, 9.0}) { gather(p, R, v); if (closed(v, R)) break; }
            for (size_t i = 0; i < v.size(); i++) {
                const Near &q = v[i];
                bool gabriel = true;         // no town s in the open disc with diameter pq: s.q > |s|^2 means inside
                for (size_t j = 0; j < i; j++) if (v[j].x * q.x + v[j].y * q.y > v[j].d2) { gabriel = false; break; }
                if (!gabriel) continue;
                double l = std::sqrt(q.d2), cx = (x[p] + x[q.id]) / 2, cy = (y[p] + y[q.id]) / 2;
                if (!B.holds(cx, cy, l / 2)) continue;
                bool rng = B.holds(cx, cy, LUNE * l);   // and no town nearer than |pq| to both
                for (size_t j = 0; rng && j < i; j++) {
                    double dx = v[j].x - q.x, dy = v[j].y - q.y;
                    if (dx * dx + dy * dy < q.d2) rng = false;
                }
                adj.push_back(q.id | (rng ? RNGBIT : 0));
            }
        }
        first[n] = u32(adj.size());
    }
};

// the town nearest to (X, Y); the point must be inside the box
static u32 nearest(const Map &M, double X, double Y) {
    for (int R = 2;; R *= 2) {
        double best = double(R) * R; u32 q = u32(M.x.size());
        int i0 = std::max(0, int(std::floor(X)) - R + M.m), i1 = std::min(M.nx - 1, int(std::floor(X)) + R + M.m);
        int j0 = std::max(0, int(std::floor(Y)) - R + M.H), j1 = std::min(M.ny - 1, int(std::floor(Y)) + R + M.H);
        for (int i = i0; i <= i1; i++)
            for (u32 p = M.cell[size_t(i) * M.ny + j0]; p < M.cell[size_t(i) * M.ny + j1 + 1]; p++) {
                double dx = M.x[p] - X, dy = M.y[p] - Y, d2 = dx * dx + dy * dy;
                if (d2 < best) { best = d2; q = p; }
            }
        if (q < M.x.size()) return q;
    }
}

struct Route { double length, seg, line, clear; int towns; };

// distances from M.a until M.b and all towns of the list are reached; the route to M.b is measured.
// If a smaller box is given, only roads whose region lies in it are used.
static Route shortest(const Map &M, bool rng, std::vector<double> &dist, std::vector<u32> &from,
                      std::vector<u32> goals = {}, const Box *small = nullptr) {
    u32 n = u32(M.x.size());
    goals.push_back(M.b);
    std::sort(goals.begin(), goals.end());
    goals.erase(std::unique(goals.begin(), goals.end()), goals.end());
    size_t left = goals.size();
    double gx = M.x[M.b] - 20;               // all goals lie to the right of this
    std::vector<char> done(goals.size(), 0);
    dist.assign(n, INF); from.assign(n, n);
    typedef std::pair<double, u32> E;
    std::priority_queue<E, std::vector<E>, std::greater<E>> Q;
    dist[M.a] = 0; Q.push({0.0, M.a});
    while (!Q.empty()) {
        E e = Q.top(); Q.pop();
        u32 p = e.second;
        if (e.first > dist[p]) continue;
        if (M.x[p] > gx) {
            auto it = std::lower_bound(goals.begin(), goals.end(), p);
            if (it != goals.end() && *it == p && !done[it - goals.begin()]) { done[it - goals.begin()] = 1; if (--left == 0) break; }
        }
        for (u32 k = M.first[p]; k < M.first[p + 1]; k++) {
            u32 w = M.adj[k];
            if (rng && !(w & RNGBIT)) continue;
            u32 q = w & ~RNGBIT;
            double l = std::hypot(M.x[p] - M.x[q], M.y[p] - M.y[q]);
            if (small && !small->holds((M.x[p] + M.x[q]) / 2, (M.y[p] + M.y[q]) / 2, rng ? LUNE * l : l / 2)) continue;
            double d = e.first + l;
            if (d < dist[q]) { dist[q] = d; from[q] = p; Q.push({d, q}); }
        }
    }
    Route R{dist[M.b], 0, 0, INF, 0};
    if (R.length == INF) return R;
    double r = M.x[M.b];
    for (u32 p = M.b; p != n; p = from[p]) {
        double X = M.x[p], Y = std::fabs(M.y[p]);
        double over = X < 0 ? -X : X > r ? X - r : 0;
        R.line = std::max(R.line, Y);
        R.seg = std::max(R.seg, std::hypot(over, Y));
        R.clear = std::min({R.clear, M.H - Y, X + M.m, M.nx - M.m - X});
        R.towns++;
    }
    return R;
}

// distances from a set of towns to all towns
static void wave(const Map &M, bool rng, std::vector<double> &dist, const std::vector<u32> &start) {
    dist.assign(M.x.size(), INF);
    typedef std::pair<double, u32> E;
    std::priority_queue<E, std::vector<E>, std::greater<E>> Q;
    for (u32 p : start) { dist[p] = 0; Q.push({0.0, p}); }
    while (!Q.empty()) {
        E e = Q.top(); Q.pop();
        u32 p = e.second;
        if (e.first > dist[p]) continue;
        for (u32 k = M.first[p]; k < M.first[p + 1]; k++) {
            u32 w = M.adj[k];
            if (rng && !(w & RNGBIT)) continue;
            u32 q = w & ~RNGBIT;
            double d = e.first + std::hypot(M.x[p] - M.x[q], M.y[p] - M.y[q]);
            if (d < dist[q]) { dist[q] = d; Q.push({d, q}); }
        }
    }
}

static std::vector<u32> column(const Map &M) {   // the towns with 0 <= x < 1
    std::vector<u32> s;
    for (u32 p = M.cell[size_t(M.m) * M.ny]; p < M.cell[size_t(M.m + 1) * M.ny]; p++) s.push_back(p);
    return s;
}

static uint64_t mix(uint64_t z) {            // splitmix64
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int strip(int r, double width) { return int(std::ceil(width * std::pow(double(r), 2.0 / 3.0))) + 20; }
static int ends(int r) { return 20 + int(std::ceil(std::sqrt(double(r)))); }

static int test() {
    int bad = 0; long roads = 0, rngroads = 0, reached = 0;
    std::vector<double> dist; std::vector<u32> from;
    for (int run = 0; run < 40; run++) {
        std::mt19937_64 g(mix(777 + run));
        Map M; M.towns(12, 8, 5, g); M.roads();
        const Box B = M.box(), S{3, 15, 5};
        u32 n = u32(M.x.size());
        std::vector<char> have(size_t(n) * n, 0);
        for (u32 p = 0; p < n; p++) for (u32 k = M.first[p]; k < M.first[p + 1]; k++)
            have[size_t(p) * n + (M.adj[k] & ~RNGBIT)] = (M.adj[k] & RNGBIT) ? 2 : 1;
        std::vector<double> W[4];            // Gabriel, RNG, and both in the smaller box S
        for (auto &w : W) w.assign(size_t(n) * n, INF);
        for (u32 p = 0; p < n; p++) for (u32 q = 0; q < n; q++) if (p != q) {
            double l = std::hypot(M.x[p] - M.x[q], M.y[p] - M.y[q]);
            double cx = (M.x[p] + M.x[q]) / 2, cy = (M.y[p] + M.y[q]) / 2;
            bool ga = true, rn = true;       // straight from the definitions
            for (u32 s = 0; s < n; s++) if (s != p && s != q) {
                if (std::hypot(M.x[s] - cx, M.y[s] - cy) < l / 2) ga = false;
                if (std::hypot(M.x[s] - M.x[p], M.y[s] - M.y[p]) < l && std::hypot(M.x[s] - M.x[q], M.y[s] - M.y[q]) < l) rn = false;
            }
            if (rn && !ga) bad++;
            ga = ga && B.holds(cx, cy, l / 2); rn = rn && B.holds(cx, cy, LUNE * l);
            size_t k = size_t(p) * n + q;
            if (have[k] != (rn ? 2 : ga ? 1 : 0)) bad++;
            if (ga) { roads++; W[0][k] = l; if (S.holds(cx, cy, l / 2)) W[2][k] = l; }
            if (rn) { rngroads++; W[1][k] = l; if (S.holds(cx, cy, LUNE * l)) W[3][k] = l; }
        }
        for (int net = 0; net < 4; net++) {  // all pairs by Floyd and Warshall
            auto &D = W[net];
            for (u32 k = 0; k < n; k++) for (u32 i = 0; i < n; i++) if (D[size_t(i) * n + k] < INF)
                for (u32 j = 0; j < n; j++) D[size_t(i) * n + j] = std::min(D[size_t(i) * n + j], D[size_t(i) * n + k] + D[size_t(k) * n + j]);
            std::vector<u32> goals;
            for (int b : {1, 2, 4}) {
                u32 q = nearest(M, 12, b), best = 0;
                for (u32 s = 0; s < n; s++) if (std::hypot(M.x[s] - 12, M.y[s] - b) < std::hypot(M.x[best] - 12, M.y[best] - b)) best = s;
                if (q != best) bad++;
                goals.push_back(q);
            }
            Route R = shortest(M, net % 2 == 1, dist, from, goals, net < 2 ? nullptr : &S);
            goals.push_back(M.b);
            for (u32 q : goals) {
                double want = D[size_t(M.a) * n + q];
                if (!(dist[q] == want || std::fabs(dist[q] - want) < 1e-9)) bad++;
                if (want < INF) reached++;
            }
            if (R.length != dist[M.b]) bad++;
            if (net < 2) {                   // the wave from a line
                std::vector<u32> s = column(M);
                size_t count = 0;
                for (u32 p = 0; p < n; p++) if (M.x[p] >= 0 && M.x[p] < 1) count++;
                if (count != s.size()) bad++;
                wave(M, net == 1, dist, s);
                for (u32 q = 0; q < n; q++) {
                    double want = INF;
                    for (u32 p : s) want = std::min(want, p == q ? 0.0 : D[size_t(p) * n + q]);
                    if (!(dist[q] == want || std::fabs(dist[q] - want) < 1e-9)) bad++;
                }
            }
        }
    }
    for (int run = 0; run < 40; run++) {     // the same for the box with the roads along its border, up to length 9
        std::mt19937_64 g(mix(999 + run));
        Map M; M.towns(12, 5, 1, g); M.roads(true);
        u32 n = u32(M.x.size());
        std::vector<char> have(size_t(n) * n, 0);
        for (u32 p = 0; p < n; p++) for (u32 k = M.first[p]; k < M.first[p + 1]; k++)
            have[size_t(p) * n + (M.adj[k] & ~RNGBIT)] = (M.adj[k] & RNGBIT) ? 2 : 1;
        for (u32 p = 0; p < n; p++) for (u32 q = 0; q < n; q++) if (p != q) {
            double l = std::hypot(M.x[p] - M.x[q], M.y[p] - M.y[q]);
            bool ga = true, rn = true;
            for (u32 s = 0; s < n; s++) if (s != p && s != q) {
                if (std::hypot(M.x[s] - (M.x[p] + M.x[q]) / 2, M.y[s] - (M.y[p] + M.y[q]) / 2) < l / 2) ga = false;
                if (std::hypot(M.x[s] - M.x[p], M.y[s] - M.y[p]) < l && std::hypot(M.x[s] - M.x[q], M.y[s] - M.y[q]) < l) rn = false;
            }
            if (l < 9 && have[size_t(p) * n + q] != (rn ? 2 : ga ? 1 : 0)) bad++;
        }
    }
    printf("test: %d errors; %ld roads in the Gabriel graph, %ld in the RNG (both directions), %ld of 640 goals reached\n", bad, roads, rngroads, reached);
    return bad ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "test")) return test();
    bool wide = argc == 5 && !strcmp(argv[1], "wide");
    bool line = argc == 5 && !strcmp(argv[1], "line");
    bool narrow = argc == 6 && !strcmp(argv[1], "box");
    if (wide || line || narrow) { argv++; argc--; }
    if (argc < 4) { fprintf(stderr, "routes R RUNS FIRST [WIDTH [STEPS]] | routes wide|line R RUNS FIRST | routes box R RUNS FIRST HALF | routes test\n"); return 2; }
    int r = atoi(argv[1]); long runs = atol(argv[2]), start = atol(argv[3]);
    double width = argc > 4 ? atof(argv[4]) : 2.0;
    bool steps = narrow ? false : argc > 5 ? atoi(argv[5]) != 0 : true;
    std::vector<double> dist; std::vector<u32> from;
    Map M;
    for (long run = start; run < start + runs; run++) {
        std::mt19937_64 g(mix(mix(uint64_t(r)) + uint64_t(run)));
        if (line) {                          // the goals lie on |y| <= Y, at least one strip width away from the border
            int Y = int(std::ceil(2 * std::pow(double(r), 2.0 / 3.0)));
            M.towns(r, Y + strip(r, width), ends(r), g); M.roads();
            std::vector<u32> goal, s = column(M);
            for (int y = -Y; y <= Y; y++) goal.push_back(nearest(M, r, y));
            for (int net = 0; net < 2; net++) {
                wave(M, net == 1, dist, s);
                printf("line %d %ld %s", r, run, net ? "rng" : "gabriel");
                for (int b = 1; b <= Y / 2; b *= 2) {
                    double sum = 0;
                    for (int i = 0; i + b <= 2 * Y; i++) { double d = dist[goal[i + b]] - dist[goal[i]]; sum += d * d; }
                    printf(" %.6f", sum / (2 * Y + 1 - b));
                }
                printf("\n");
            }
            fflush(stdout);
            continue;
        }
        if (wide) {
            Box S{double(ends(r)), double(r + ends(r)), double(strip(r, width))};
            int H = std::max(int(0.55 * r) + 15, strip(r, width)), m = std::max(int(0.22 * r) + 15, ends(r));
            M.towns(r, H, m, g); M.roads();
            for (int net = 0; net < 2; net++) {
                double full = shortest(M, net == 1, dist, from).length, part = shortest(M, net == 1, dist, from, {}, &S).length;
                bool certain = std::sqrt(full * full - double(r) * r) / 2 + 13 <= H && (full - r) / 2 + 13 <= m;
                printf("wide %d %ld %s %.9f %.9f %d\n", r, run, net ? "rng" : "gabriel", full, part, certain ? 1 : 0);
            }
            fflush(stdout);
            continue;
        }
        if (narrow) M.towns(r, std::max(2, int(std::lround(width))), int(std::ceil(r / 20.0)), g);
        else M.towns(r, strip(r, width), ends(r), g);
        M.roads(narrow);
        std::vector<u32> goals;
        if (steps) for (int b = 1; double(b) * b * b <= double(r) * r; b *= 2) goals.push_back(nearest(M, r, b));
        for (int net = 0; net < 2; net++) {
            const char *name = net ? "rng" : "gabriel";
            Route R = shortest(M, net == 1, dist, from, goals);
            printf("%d %ld %s %.9f %.6f %.6f %.4f %d\n", r, run, name, R.length, R.seg, R.line, R.clear, R.towns);
            if (steps) {
                printf("step %d %ld %s", r, run, name);
                for (u32 q : goals) printf(" %.6f", dist[q] - R.length);
                printf("\n");
            }
        }
        fflush(stdout);
    }
    return 0;
}
