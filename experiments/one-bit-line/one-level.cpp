// One level of the law of "One bit on the line of integers, with a prepared start", written out, with an adversary.
//
// WHAT IS RUN. Cells of one level live on half places: a body is two neighbouring half places, so foreign cells can
// overlap by half a body. All cells of this level step together; the big cells (blocks) have any phase. The word v of a
// block is a short word; the law of the BIG cells is replaced by a test law big() that mixes all it reads into a hash,
// orders a missing neighbour and sometimes dies. So every false reading shows up in the next word.
// WHAT IS SHORTENED (not tested here): the tape machine inside a pass (one sweep collects, one sweep writes back), the
// recursion theorem, different phases of the cells of this level, two cells of different classes on exactly one body.
// ONE DEVIATION: an order by (F) is not given if the new cell would be farther than R from the permanent cells.
// THE CONSTANTS ARE SCALED DOWN. Every inequality of the proof that is used on one level is checked in Par::check().
// WHAT IS CHECKED. A0-A3 for the big cells, exactly as defined in the text, and that an undisputed big cell that lived
// before loses at most 3 passes per stage. FORECAST, written before the first run: no violation. This proves nothing.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long i64;
typedef unsigned long long u64;
static const i64 INF = INT64_MAX / 4;

static u64 mix(u64 z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
struct Rng {
    u64 s;
    explicit Rng(u64 x = 1) : s(mix(x)) {}
    u64 next() { s += 0x9e3779b97f4a7c15ULL; return mix(s); }
    i64 below(i64 n) { return n <= 0 ? 0 : (i64)(next() % (u64)n); }
    bool p(double q) { return (double)(next() >> 11) * 0x1.0p-53 < q; }
};

// ---------------------------------------------------------------- constants
struct Par {
    int s, S2, D, R, Q, E, tau, N, th, cp = 20;  // E = Q/8, tau stands for 5000, N for 100, th for 75
    i64 P, U, G0;
    static const int L = 2;  // letters of one copy
    int birthD = 0;  // distance to the permanent cells that a newborn cell shows; the law says R, 0 is a known mistake
    int shortP = 0;  // 0: every inequality holds. Otherwise P = shortP * Q, only for runs WITHOUT islands or for comparing two programs
    explicit Par(int s_ = 3, int N_ = 24, int sp = 0) : s(s_), N(N_), shortP(sp) {
        S2 = s + 4; D = 2 * S2; R = 3 * S2 + 3; E = 2 * R + S2 + L + 1; Q = 8 * E;
        tau = 8 * 3 * S2; th = 3 * N / 4; birthD = R;
        P = sp ? (i64)sp * Q : 6LL * Q * Q; while (P % 20) P += 4LL * Q;
        U = 59LL * N * P; G0 = 12LL * N * P;
    }
    int W0() const { return 4 * Q + 8; }  // place of the first block
    void check() const {
        auto need = [this](bool b, const char* t) { printf("  %s  %s\n", b ? "ok  " : shortP ? "not used" : "FAIL", t); if (!b && !shortP) exit(2); };
        printf("constants: s=%d S2=%d D=%d R=%d Q=%d tau=%d N=%d th=%d P=%lld U=%lld\n", s, S2, D, R, Q, tau, N, th, (long long)P, (long long)U);
        need(s >= L, "an island can write a whole copy");
        need(S2 < D, "a false run is shorter than D");
        need(S2 + D < R, "the hole of an island is less than R");
        need(2 * R + S2 < E, "foreigners at a border do not reach copy 1");
        need(7 * E + L - 1 + 2 * R + S2 < Q, "foreigners at a border do not reach copy 7");
        need(4 * (S2 + D) < tau, "extension cells wait longer than the closing of a hole");
        need((10LL * tau + tau + 8) * Q < P, "false extension cells are gone in less than a pass");
        need(5LL * Q * Q < P, "an extension is complete in less than a pass");
        need(3LL * D + 20LL * R < Q * 4LL, "(D) and (F) are short");
        need(N - 6 >= th && 2 * (N - 6) > N, "six lost passes leave a result");
        need(8 * (19 * th) + 8 * (15 * th / 2) > 8 * 19 * N + 8 * 9, "Step 3: two living classes cannot share a place");
        need(U % 20 == 0 && P % (4LL * Q) == 0 && 24LL * Q < P, "clock");
        if (shortP) { printf("SHORT PASSES: no islands in this mode (or only a comparison of two programs)\n"); if (4LL * Q * Q >= 5LL * N * P) exit(2); }
    }
};
static Par A;

// ---------------------------------------------------------------- words of big cells and the test law
typedef array<u64, 2> Word;
enum { T_WORD = 1, T_NOB, T_DEAD, T_NOORD, T_WALL, T_ORDL, T_ORDR };
static Word pack(int type, int beta, int ad, i64 nn, u64 h) {
    Word w; w[0] = (u64)type | ((u64)beta << 4) | ((u64)(ad & 0xffff) << 8) | ((u64)(nn & 0xffffffff) << 24); w[1] = h; return w;
}
static Word special(int type) { Word w; w[0] = (u64)type; w[1] = mix(1000 + type); return w; }
static int typ(const Word& w) { return (int)(w[0] & 15); }
static int typ0(u64 l) { return (int)(l & 15); }
static int wbeta(const Word& w) { return (int)((w[0] >> 4) & 1); }
static int wad(const Word& w) { return (int)((w[0] >> 8) & 0xffff); }
static i64 wnn(const Word& w) { return (i64)((w[0] >> 24) & 0xffffffff); }
static bool g_deaths = false;
struct Big { Word w, o; };
static Big big(const Word& v, const Word& l, const Word& r) {
    u64 h = mix(v[1] ^ mix(l[1] + 3 * l[0]) ^ (mix(r[1] + 5 * r[0]) * 0x2545F4914F6CDD1DULL));
    i64 nn = wnn(v) + 1;
    Big b; b.w = pack(T_WORD, wbeta(v), wad(v), nn, h); b.o = special(T_NOORD);
    if (g_deaths && (h >> 9) % 23 == 0) { b.w = special(T_DEAD); return b; }
    if (nn % 2 == 0 && typ(r) == T_NOB) b.o = pack(T_ORDR, wbeta(v), wad(v) + 1, nn, mix(h ^ 1111));
    if (nn % 2 == 1 && typ(l) == T_NOB) b.o = pack(T_ORDL, wbeta(v), wad(v) - 1, nn, mix(h ^ 2222));
    return b;
}
static Word ordered(const Word& o) { return pack(T_WORD, wbeta(o), wad(o), wnn(o), o[1]); }

// ---------------------------------------------------------------- the state of a cell
enum { V, W, O, RL, RR, NL };
enum { PERM, PROV, EXT };
struct Let { u64 v = 0; bool ok = false; };
struct Tally {
    u64 v[5]; uint8_t c[5]; uint8_t k = 0, tot = 0;
    void add(u64 x) { if (tot < 250) tot++; for (int i = 0; i < k; i++) if (v[i] == x) { c[i]++; return; } if (k < 5) { v[k] = x; c[k++] = 1; } }
    void clr() { k = 0; tot = 0; }
};
struct MSig {  // the head or signal of the present pass
    i64 t = -1; int ph = -1; bool ok = false, pg = false, pl = false;
    u64 w[NL][7][2]; uint8_t seen[NL][7]; uint8_t good[7]; bool have[NL]; Word mj[NL]; Word x;
    void clr() { memset(seen, 0, sizeof seen); memset(good, 0, sizeof good); memset(have, 0, sizeof have); ok = true; pg = pl = false; x = special(T_NOB); }
};
struct GSig { i64 t = -1; uint8_t seen[7]; bool order = false; };  // a growing sweep
struct Cell {
    bool alive = false; int addr = 0; i64 start = 0; int beta = 0, kind = PERM;
    int cL = 0, cR = 0, d = 0; i64 low = -1, lastSw = 0; int noOrd = 0;
    i64 num = -1; bool broken = false, gOk = false, pG = false, pL = false; int tG = 0, tL = 0;
    Let lt[NL]; Let pr[NL]; Tally ty[NL]; MSig m; GSig g[2];
};
static int copyOf(int a, int& j) {  // number 0..6 of the copy, or -1
    int c = a < 0 ? a + A.Q : a >= A.Q ? a - A.Q : a; int i = c / A.E; j = c % A.E; return (i >= 1 && j < A.L) ? i - 1 : -1;
}
static bool isBlk(int a) { return a >= 0 && a < A.Q; }
static bool isExt(int a) { return (a >= A.Q && a < 2 * A.Q) || (a < 0 && a >= -A.Q); }

// ---------------------------------------------------------------- the time table
struct When { int st; bool alone; i64 pi, t; };
static When when(i64 n) {
    When w; w.pi = n / A.P; w.t = n % A.P;
    if (w.pi < 19LL * A.N) { w.st = (int)(w.pi / A.N) + 1; w.alone = true; }
    else { i64 q = w.pi - 19LL * A.N; w.st = 20 + (int)(q / (2 * A.N)); w.alone = q % 2 == 0; }
    return w;
}
static i64 stageStart(int st) { return st <= 20 ? (st - 1LL) * A.N * A.P : (19LL * A.N + (st - 20LL) * 2 * A.N) * A.P; }
// phases: 0 clear> 1 clear< 2 work> 3 work< 4 check> 5 check<; reading (stage 4): 10 send> 11 in> 12 send< 13 in< 14 self> 15 good> 16 self< 17 good<
static const int PH4[12] = {0, 1, 10, 11, 12, 13, 14, 15, 16, 17, 4, 5};
static int dirOf(int ph) { return (ph == 0 || ph == 2 || ph == 4 || ph == 10 || ph == 11 || ph == 14 || ph == 15) ? 1 : -1; }
struct Slot { bool on; int ph, lo, M, idxDue; i64 id; };  // what is due at this age
static Slot slot(const When& w) {
    Slot s; s.on = false; s.ph = -1; s.lo = 0; s.M = A.Q; s.idxDue = -1; s.id = w.pi * 2;
    if (w.alone) {
        i64 tt = w.t - 1; int n = w.st == 4 ? 12 : 6;
        if (tt >= 0 && tt < (i64)n * A.Q) { int k = (int)(tt / A.Q); s.on = true; s.ph = w.st == 4 ? PH4[k] : k; s.idxDue = (int)(tt % A.Q); }
    } else {
        int h = w.t < 12LL * A.Q ? 0 : 1; s.id += h; s.M = 2 * A.Q; s.lo = h ? -A.Q : 0;
        i64 tt = w.t - 12LL * A.Q * h - 1;
        if (tt >= 0 && tt < 12LL * A.Q) { s.on = true; s.ph = (int)(tt / s.M); s.idxDue = (int)(tt % s.M); }
    }
    return s;
}

// ---------------------------------------------------------------- what a pass collects and computes
static void collect(MSig& m, const Cell& c, bool alone) {
    int j, i = copyOf(c.addr, j); if (i < 0) return;
    if (isBlk(c.addr)) {
        for (int x = 0; x < NL; x++) { if (!alone && x != V && x != O) continue; if (c.lt[x].ok) { m.w[x][i][j] = c.lt[x].v; m.seen[x][i]++; } }
        if (c.gOk) m.good[i]++;
    } else if (!alone && c.lt[V].ok) { m.w[RL][i][j] = c.lt[V].v; m.seen[RL][i]++; }  // copies in the extension
}
static bool four(const MSig& m, int x, Word& out) {  // the word that at least 4 valid copies show
    for (int i = 0; i < 4; i++) {
        if (m.seen[x][i] < A.L) continue; int n = 0;
        for (int k = 0; k < 7; k++) if (m.seen[x][k] >= A.L && m.w[x][k][0] == m.w[x][i][0] && m.w[x][k][1] == m.w[x][i][1]) n++;
        if (n >= 4) { out[0] = m.w[x][i][0]; out[1] = m.w[x][i][1]; return true; }
    }
    return false;
}
static void propose(MSig& m, int st, bool alone, int side) {
    memset(m.have, 0, sizeof m.have); m.pl = false; int g = 0; for (int i = 0; i < 7; i++) g += m.good[i] >= A.L; m.pg = g >= 4;
    auto keep = [&](int x) { m.have[x] = four(m, x, m.mj[x]); };
    if (!alone) {
        Word o; if (st <= 38) { if (four(m, O, o) && typ(o) == (side > 0 ? T_ORDR : T_ORDL)) { m.have[V] = true; m.mj[V] = ordered(o); } }
        else if (four(m, RL, o)) m.pl = true;
        return;
    }
    if (st <= 3) keep(V);
    else if (st >= 5 && st <= 7) for (int x : {(int)RL, (int)RR}) {
        keep(x); if (!m.have[x]) { int nv = 0; for (int i = 0; i < 7; i++) nv += m.seen[x][i] >= A.L; if (nv >= 5) { m.have[x] = true; m.mj[x] = special(T_NOB); } } }
    else if (st == 8) {
        Word v, l, r; if (four(m, V, v) && four(m, RL, l) && four(m, RR, r) && typ(v) == T_WORD) { Big b = big(v, l, r); m.mj[W] = b.w; m.mj[O] = b.o; m.have[W] = m.have[O] = true; }
    } else if (st >= 9 && st <= 11) { keep(W); keep(O); }
    else if (st >= 12 && st <= 38) { keep(V); keep(W); keep(O); }
    else if (st == 39) { Word w; if (four(m, W, w) && typ(w) == T_WORD && m.pg) m.pl = true; }
}
static void take(Cell& c, const MSig& m, bool alone) {  // proposals
    if (!alone && isBlk(c.addr)) return;
    c.pL = m.pl; int j, i = copyOf(c.addr, j); if (i < 0) return;
    if (alone) c.pG = m.pg;
    for (int x = 0; x < NL; x++) if (m.have[x]) { c.pr[x].v = m.mj[x][j]; c.pr[x].ok = true; }
}
static void vote(Cell& c, bool alone) {
    if (!alone && isBlk(c.addr)) return;
    if (c.pL) c.tL++;
    if (c.pG) c.tG++;
    for (int x = 0; x < NL; x++) if (c.pr[x].ok) c.ty[x].add(c.pr[x].v);
    if (alone) c.kind = PERM;
}
static void clearWork(Cell& c, i64 id) { c.num = id; c.broken = false; c.pG = c.pL = false; for (auto& p : c.pr) p.ok = false; }
static void stageEnd(Cell& c, int st) {  // rule (R)
    int j, i = copyOf(c.addr, j); bool blk = isBlk(c.addr);
    if (i >= 0) for (int x = 0; x < NL; x++) {
        bool due = blk ? (st <= 3 ? x == V : st <= 7 ? (x == RL || x == RR) : st <= 11 ? (x == W || x == O) : st <= 38 ? (x == V || x == W || x == O) : false) : (st >= 20 && st <= 38 && x == V);
        if (!due) continue;
        Tally& t = c.ty[x]; int b = -1; for (int k = 0; k < t.k; k++) if (b < 0 || t.c[k] > t.c[b]) b = k;
        c.lt[x].ok = false; if (t.tot < A.th) continue;
        if (st == 4) { c.lt[x].v = 2 * t.c[b] > t.tot ? t.v[b] : special(T_NOB)[j]; c.lt[x].ok = true; }
        else if (2 * t.c[b] > A.N) { c.lt[x].v = t.v[b]; c.lt[x].ok = true; }
    }
    if (blk) c.gOk = c.tG >= A.th;
    for (auto& t : c.ty) t.clr();
    c.tG = c.tL = 0;
}

// ---------------------------------------------------------------- islands and policies
struct Isl { i64 t0; int x0, pat; u64 seed; };
struct Policy { int win; double accept, pNob, pDie; };  // who wins a fight, is an order on a disputed body accepted, false "nobody", death
struct Rec { i64 org, start; int beta; int fin = 0; bool v4 = false, w4 = false, o4 = false, fiat = false; Word v, w, o; int fs[41]; Rec() { memset(fs, 0, sizeof fs); } };
typedef tuple<i64, i64, int> RK;

struct World {
    int X, W0, blocks; i64 T = 0, Tend; bool skip; Rng rng; Policy pol; vector<Isl> isl;
    vector<Cell> c; vector<i64> wk, nobT, hold, skipAt; vector<int> back;
    struct St { i64 t[2], k[2]; }; vector<St> st;
    priority_queue<pair<i64, int>, vector<pair<i64, int>>, greater<pair<i64, int>>> pq;
    struct Ev { i64 t; int type, a, b; bool operator<(const Ev& o) const { return t > o.t; } };  // 0 fight 1 death 2 false nobody 3 insert block
    priority_queue<Ev> ev; vector<tuple<i64, i64, int, Word>> inserts;
    unordered_map<i64, int> census; map<RK, Rec> recs; i64 lastDisp = -INF; u64 steps = 0; set<tuple<i64, i64, int, int>> scans;
    struct Ord { int x, y; Cell n; i64 key; bool f; }; vector<Ord> ords; vector<Cell> buf; vector<int> bx; vector<char> bd;

    World(int nb, i64 periods, u64 seed, bool sk) : blocks(nb), skip(sk), rng(seed) {
        W0 = A.W0(); X = 2 * W0 + 2 * A.Q * nb; Tend = periods * A.U; pol = {0, 0.5, 0.1, 0.05};
        c.resize(X); wk.assign(X, INF); nobT.assign(X, -1); hold.assign(X, -1); skipAt.assign(X + 8 * A.Q, -1); back.assign(X, 1); idle.assign(X, 0); sweptAt.assign(X, -1); st.assign(X, St{{-INF, -INF}, {0, 0}});
    }
    bool in(int x) const { return x >= 2 && x < X - 2; }
    static i64 md(i64 a, i64 m) { a %= m; return a < 0 ? a + m : a; }
    i64 key(const Cell& k, int x) const { return ((x - 2LL * k.addr + 8 * A.Q) * A.U + md(k.start, A.U)) * 2 + k.beta; }
    i64 group(const Cell& k, int x) const { return (md(x - 2LL * k.addr, 2 * A.Q) * A.U + md(k.start, A.U)) * 2 + k.beta; }
    void wake(int x, i64 t) { if (in(x) && c[x].alive && t < wk[x]) { wk[x] = t; pq.push({t, x}); } }
    void around(int x, i64 t) { for (int d = -3; d <= 3; d++) if (in(x + d)) wake(x + d, t); }
    void stamp(int x, i64 k, i64 t) { St& q = st[x]; int i; if (q.k[0] == k) i = 0; else if (q.k[1] == k) i = 1; else { i = q.t[0] < q.t[1] ? 0 : 1; q.t[i] = -INF; } q.k[i] = k; q.t[i] = max(q.t[i], t); }
    // sweeps without any effect are not simulated one by one; every change anywhere wakes their starting cells again
    vector<char> idle; vector<int> sleepers; priority_queue<pair<i64, int>, vector<pair<i64, int>>, greater<pair<i64, int>>> jumps;
    void bump(i64 t) { for (int x : sleepers) { idle[x] = 0; wake(x, t); } sleepers.clear(); }
    i64 horizon() const { i64 h = INF; for (auto& i : isl) if (i.t0 + A.s > T) h = min(h, i.t0); if (!ev.empty()) h = min(h, ev.top().t); return h; }
    void unset(int x, i64 t) { if (!c[x].alive) return; i64 g = group(c[x], x); if (--census[g] == 0) census.erase(g); stamp(x, key(c[x], x), t); c[x].alive = false; for (int d = -3; d <= 3; d++) if (in(x + d)) { hold[x + d] = -1; for (i64& u : st[x + d].t) u = min(u, t); } lastDisp = min(lastDisp, t); bump(t); around(x, t); }
    void put(int x, const Cell& k, i64 t) { if (!in(x)) return; unset(x, t); c[x] = k; c[x].alive = true; census[group(k, x)]++; wk[x] = INF; hold[x] = -1; back[x] = 1; idle[x] = 0; bump(t); around(x, t); }
    bool disputed(int x, i64 k, i64 t) const {
        for (int d : {-1, 1}) { if (c[x + d].alive) return true; for (int i = 0; i < 2; i++) if (st[x + d].t[i] >= t - A.cp) return true; }
        if (c[x].alive && key(c[x], x) != k) return true;
        for (int i = 0; i < 2; i++) if (st[x].k[i] != k && st[x].t[i] >= t - A.cp) return true;
        return false;
    }
    bool wins(int a, int b) {  // does the newcomer a beat b
        switch (pol.win) { case 0: return rng.p(0.5); case 1: return true; case 2: return false; case 3: return mix((u64)key(c[a], a)) < mix((u64)key(c[b], b)); default: return (mix((u64)key(c[a], a) ^ (u64)(T / (A.P * 3))) & 1) != 0; }
    }
    void trouble(int z, i64 t, i64 until) {  // the adversary uses that z is disputed in [t, until]
        if (!in(z) || !c[z].alive) return; lastDisp = max(lastDisp, until); bump(t);
        if (rng.p(pol.pNob)) ev.push({t + rng.below(until - t + 1), 2, z, 0});
        if (rng.p(pol.pDie)) ev.push({t + rng.below(min<i64>(until - t, A.cp) + 1), 1, z, 0});
    }
    void meet(int y, i64 t) { for (int d : {-1, 1}) if (c[y + d].alive) { ev.push({t + rng.below(6), 0, y, y + d}); trouble(y, t, t + A.cp); trouble(y + d, t, t + A.cp); } }

    const Cell* rd(int x, int side) const {  // A1: the true state of the partner, or nobody
        int y = x + 2 * side; const Cell &m = c[x], &n = c[y];
        if (!n.alive || n.start != m.start || n.beta != m.beta || nobT[y] == T) return nullptr;
        if (n.addr == m.addr + side) return &n;
        if (side > 0 && m.addr == A.Q - 1 && n.addr == 0) return &n;
        if (side < 0 && m.addr == 0 && n.addr == A.Q - 1) return &n;
        return nullptr;
    }
    bool wall(int x, const Cell& k, int side) const { int o = x - 2 * k.addr; return md(k.start, A.U) == 0 && k.beta == 0 && o == (side < 0 ? W0 : W0 + 2 * A.Q * (blocks - 1)); }
    Rec& rec(i64 org, i64 start, int beta) { Rec& r = recs[RK(org, start, beta)]; r.org = org; r.start = start; r.beta = beta; return r; }

    bool quiet(i64 t, i64 len) const {
        if (!skip || census.size() != 1 || t - lastDisp < 3 * A.cp) return false;
        for (auto& i : isl) if (i.t0 < t + len && i.t0 + A.s + 10 > t) return false;
        if (!ev.empty() && ev.top().t < t + len) return false;
        return true;
    }
    int present(int org, int from, int to, const Cell& like) const { int n = 0; for (int a = from; a < to; a++) { int x = org + 2 * a; if (!in(x)) continue; const Cell& k = c[x]; if (k.alive && k.addr == a && k.start == like.start && k.beta == like.beta) n++; } return n; }
    int anyIn(int org) const { int n = 0; for (int a = 0; a < A.Q; a++) { int x = org + 2 * a; if (in(x) && c[x].alive) n++; } return n; }
    // One whole undisturbed pass at once. Same functions as the slow way; "--validate" compares both.
    bool fastPass(int x, const When& w, i64 id) {
        const Cell me = c[x]; int org = x - 2 * me.addr, Q = A.Q; if (!quiet(T, 25LL * Q)) return false;
        static MSig m, m2; m.clr();
        if (present(org, 0, Q, me) != Q) return false;
        if (w.alone) {
            for (int a = 0; a < Q; a++) collect(m, c[org + 2 * a], true);
            if (w.st == 4) {
                Word in_[2];
                for (int d = 0; d < 2; d++) {
                    int side = d ? 1 : -1, no = org + 2 * Q * side; in_[d] = special(T_NOB);
                    if (wall(x, me, side)) { in_[d] = special(T_WALL); continue; }
                    int any = anyIn(no); if (!any) continue;
                    if (present(no, 0, Q, me) != Q) return false;
                    m2.clr(); for (int a = 0; a < Q; a++) collect(m2, c[no + 2 * a], true);
                    Word v; if (four(m2, V, v)) { in_[d] = v; if (wbeta(v) != me.beta) in_[d] = special(T_NOB); }
                }
                Word v; if (four(m, V, v) && wbeta(v) != me.beta) return true;
                m.have[RL] = m.have[RR] = true; m.mj[RL] = in_[0]; m.mj[RR] = in_[1]; m.pg = false; m.pl = false;
                int g = 0; for (int i = 0; i < 7; i++) g += m.good[i] >= A.L; m.pg = g >= 4;
            } else { Word v; if (four(m, V, v) && wbeta(v) != me.beta) return true; propose(m, w.st, true, 0); }
            for (int a = 0; a < Q; a++) { Cell& k = c[org + 2 * a]; int kd = k.kind; clearWork(k, id); take(k, m, true); vote(k, true); if (kd != PERM) around(org + 2 * a, T + 1); }
            Rec& r = rec(org, me.start, me.beta); r.fin++; r.fs[w.st]++;
            return true;
        }
        int side = me.addr == 0 ? 1 : -1, e0 = side > 0 ? Q : -Q; int n = present(org, e0, e0 + Q, me); if (n == 0) return true; if (n != Q) return false;
        for (int a = min(0, e0); a < max(Q, e0 + Q); a++) collect(m, c[org + 2 * a], false);
        Word v; if (four(m, V, v) && wbeta(v) != me.beta) return true;
        propose(m, w.st, false, side);
        for (int a = e0; a < e0 + Q; a++) { Cell& k = c[org + 2 * a]; clearWork(k, id); take(k, m, false); vote(k, false); }
        return true;
    }
    // One undisturbed growing sweep at once. Returns false if the slow way is needed.
    bool fastSweep(int x, int d, i64 n1) {
        const Cell& me = c[x]; int Q = A.Q; if (!quiet(T, 4LL * Q)) return false;
        for (int s = 13; s <= 39; s++) { i64 b = stageStart(s); if (b >= n1 - 1 && b <= n1 + 3LL * Q) return false; }
        if (n1 + 3LL * Q >= A.U) return false;
        int seen[7] = {0}; int xx = x, a = me.addr, n = 0;
        vector<int> path;
        while (true) {
            const Cell& k = c[xx]; path.push_back(xx); int j, i = copyOf(k.addr, j);
            if (isBlk(k.addr) && i >= 0 && k.lt[O].ok && k.gOk && (j > 0 || typ0(k.lt[O].v) == (d > 0 ? T_ORDR : T_ORDL))) seen[i]++;
            const Cell& q = c[xx + 2 * d]; if (!(q.alive && q.start == me.start && q.beta == me.beta && q.addr == k.addr + d)) break;
            xx += 2 * d; a += d;
        }
        if (d > 0 ? a < Q - 1 : a > 0) return false;
        for (int i = 0; i < 7; i++) n += seen[i] >= A.L;
        bool order = n >= 4; bool last = d > 0 ? a == 2 * Q - 1 : a == -Q; const Cell& q = c[xx + 2 * d];
        bool partner = q.alive && q.start == me.start && q.beta == me.beta && ((d > 0 && a == Q - 1 && q.addr == 0) || (d < 0 && a == 0 && q.addr == Q - 1));
        if (order && !last && !partner) {  // jump to the end of the chain; the last cell does the rest
            if (path.size() < 2) return false;
        }
        for (int p : path) if (isExt(c[p].addr) && !order && c[p].noOrd >= 8) return false;
        i64 t0 = T + 1; for (size_t i = 0; i < path.size(); i++) { Cell& k = c[path[i]]; if (isExt(k.addr)) { if (order && !last && !partner && i + 1 == path.size()) break; k.lastSw = t0 + (i64)i; k.noOrd = order ? 0 : k.noOrd + 1; } }
        if (order && !last && !partner) { size_t i = path.size() - 1; Cell& k = c[path[i - 1]]; GSig& g = k.g[d > 0]; g.t = t0 + (i64)i - 1; memset(g.seen, 0, sizeof g.seen); g.order = true; jumps.push({t0 + (i64)i - 1, path[i]}); }
        else if (!isExt(c[path.back()].addr) && !order && horizon() - 5LL * Q > T + 4LL * Q) { idle[x] = 1; sleepers.push_back(x); }
        return true;
    }
    vector<i64> sweptAt;
    void before(int x) {  // undisturbed passes and sweeps that start in this step
        const Cell& o = c[x]; int a = o.addr; i64 n1 = T - o.start + 1; if (!skip || n1 < 1 || n1 >= A.U) return;
        if (idle[x] && T >= horizon() - 5LL * A.Q) idle[x] = 0;
        if (a == 0 || a == -A.Q) {
            When w = when(n1); Slot s = slot(w); int org = x - 2 * a + 4 * A.Q;
            if (s.on && s.ph == 0 && s.idxDue == 0 && a == s.lo && org >= 0 && org < (int)skipAt.size()) { if (fastPass(x, w, s.id)) skipAt[org] = o.start + w.pi * A.P + (w.alone ? 0 : (s.lo < 0 ? 2 : 1)); }
        }
        for (int d : {1, -1}) if (a == (d > 0 ? A.E : 7 * A.E + A.L - 1) && n1 >= A.G0 && (n1 - A.G0) % (4LL * A.Q) == 0) if (fastSweep(x, d, n1)) sweptAt[x] = T * 2 + (d > 0);
    }

    i64 nextDue(int x, i64 t1) const {
        const Cell& k = c[x]; int a = k.addr; i64 n1 = t1 - k.start + 1; i64 best = k.start + A.U - 1;
        for (int s = 2; s <= 39; s++) { i64 b = stageStart(s); if (b >= n1) { best = min(best, k.start + b - 1); break; } }
        if (a == 0 || a == A.Q - 1 || a == 2 * A.Q - 1 || a == -A.Q) {
            i64 t = n1 % A.P, base = n1 - t; i64 q = t <= 1 ? 0 : (t - 1 + A.Q - 1) / A.Q; int org = x - 2 * a + 4 * A.Q;
            if (org >= 0 && org < (int)skipAt.size()) { i64 p0 = k.start + base; bool al = when(base).alone; while (q < 24 && skipAt[org] == p0 + (al ? 0 : q < 12 ? 1 : 2)) q++; }
            best = min(best, k.start - 1 + (q < 24 ? base + 1 + q * A.Q : base + A.P + 1));
        }
        if (idle[x]) best = min(best, max(t1, horizon() - 5LL * A.Q));
        else if (a == A.E || a == 7 * A.E + A.L - 1) { i64 m = n1 <= A.G0 ? 0 : (n1 - A.G0 + 4LL * A.Q - 1) / (4LL * A.Q); best = min(best, k.start - 1 + A.G0 + m * 4 * A.Q); }
        if (k.low >= 0) best = min(best, k.low + 3 * A.D);
        if (isExt(a)) best = min(best, k.lastSw + (i64)A.tau * A.Q);
        if (isBlk(a) && k.cL + k.cR + (k.kind == PERM) >= A.D) {
            i64 from = max(t1, hold[x]); int di = k.kind == PERM ? 0 : k.d;
            if (di + 1 <= A.R) {
                if (a < A.Q - 1 && !rd2(x, 1)) best = min(best, from + md(0 - (from - k.start), 20));
                if (a > 0 && !rd2(x, -1)) best = min(best, from + md(10 - (from - k.start), 20));
            }
        }
        return max(best, t1);
    }
    bool rd2(int x, int side) const { const Cell &m = c[x], &n = c[x + 2 * side]; return n.alive && n.start == m.start && n.beta == m.beta && n.addr == m.addr + side; }
    void resched(int x) { i64 t = nextDue(x, T + 1); if (t < wk[x]) { wk[x] = t; pq.push({t, x}); } }

    // ------------------------------------------------------------ the law: state at time T -> state at time T+1
    bool law(int x, Cell& n) {  // returns false if the cell dies
        const Cell& o = c[x]; n = o; int a = o.addr, Q = A.Q; i64 age = T - o.start; bool blk = isBlk(a), ext = isExt(a);
        if (!(blk || ext) || (blk && o.kind == EXT) || (ext && o.kind != EXT) || age < 0 || age >= A.U) return false;
        const Cell *l = rd(x, -1), *r = rd(x, 1); bool sl = l && l->addr == a - 1, sr = r && r->addr == a + 1;
        auto cnt = [&](const Cell* p, bool same, bool left) { if (!same || (blk && !isBlk(p->addr))) return 0; return min(A.D, (left ? p->cL : p->cR) + (p->kind != PROV)); };
        auto dis = [&](const Cell* p, bool same) { return !same || !isBlk(p->addr) ? A.R + 1 : min(A.R + 1, (p->kind == PERM ? 0 : p->d) + 1); };
        n.cL = cnt(l, sl, true); n.cR = cnt(r, sr, false); n.d = o.kind == PROV ? min(dis(l, sl), dis(r, sr)) : 0;
        // (D)
        if (n.cL + n.cR + (o.kind != PROV) < A.D) { if (n.low < 0) n.low = T; if (T - n.low >= 3 * A.D) return false; } else n.low = -1;
        if (o.kind == PROV && n.d > A.R) return false;
        // (L) and the change of period
        if (age == A.U - 1) {
            if (o.tL < A.th) return false;
            n.start += A.U; n.kind = PERM;
            if (blk) { n.lt[V] = o.lt[W]; } else { n.addr = a < 0 ? a + Q : a - Q; for (int y : {(int)W, (int)O, (int)RL, (int)RR}) n.lt[y].ok = false; }
            n.gOk = true; clearWork(n, -1); for (auto& t : n.ty) t.clr(); n.tG = n.tL = 0; n.m.t = n.g[0].t = n.g[1].t = -1; n.lastSw = T + 1; n.noOrd = 0;
            return true;
        }
        i64 n1 = age + 1; When w = when(n1); Slot s = slot(w); int j;
        for (int q = 2; q <= 39; q++) if (n1 == stageStart(q)) { stageEnd(n, q - 1); if (!sleepers.empty()) bump(T + 1); int i = copyOf(a, j); if (blk && i >= 0 && j == 0 && (q == 2 || q == 13)) scans.insert(make_tuple(x - 2LL * a, o.start, o.beta, q)); }
        bool dom = a >= s.lo && a < s.lo + s.M; int idx = dirOf(s.ph) > 0 ? a - s.lo : s.lo + s.M - 1 - a; int dir = dirOf(s.ph); bool due = s.on && dom && idx == s.idxDue;
        i64 passT = o.start + w.pi * A.P + (w.alone ? 0 : (s.lo < 0 ? 2 : 1)); int org = x - 2 * a + 4 * Q;
        if (due && org >= 0 && org < (int)skipAt.size()) {
            if (skipAt[org] == passT) due = false;  // this pass was done at once by before()
        }
        const Cell* src = dir > 0 ? (sl ? l : nullptr) : (sr ? r : nullptr); bool got = false;
        if (due) {
            bool first = idx == 0; int ph = s.ph; const MSig* from = nullptr; MSig& m = n.m;
            if (!first) { if (src && src->m.t == T && src->m.ph == ph) from = &src->m; if (from) { m = *from; got = true; } }
            else if (ph == 0 || ph == 2 || ph == 4 || ph == 10 || ph == 12 || ph == 14 || ph == 16) { m.clr(); got = true; }
            else if (ph == 1 || ph == 3 || ph == 5) { if (o.m.t == T && o.m.ph == ph - 1) got = true; if (ph == 5 && !o.m.ok) got = false; }
            else {  // the border in the reading stage
                const Cell* p = dir > 0 ? l : r; bool okp = p && p->addr == (dir > 0 ? Q - 1 : 0) && p->m.t == T && p->m.ph == ph - 1; Word v; bool wl = wall(x, o, -dir);
                if (ph == 11 || ph == 13) { MSig q; if (okp) q = p->m; m.clr(); m.x = special(T_NOB); if (wl) m.x = special(T_WALL); else if (okp && four(q, V, v)) m.x = v; }
                else { bool g = wl || (okp && p->m.ok); m.clr(); m.ok = g; }
                got = true;
            }
            if (got) {
                m.t = T + 1; m.ph = ph;
                if (ph == 0) { clearWork(n, s.id); collect(m, n, w.alone); }
                if (ph == 1 && first) { m.have[V] = four(m, V, m.mj[V]); int g = 0; for (int e = 0; e < 7; e++) g += m.good[e] >= A.L; m.pg = g >= 4; }
            }
        }
        if (n.num == s.id && dom) { if (a - 1 >= s.lo && !sl) n.broken = true; if (a + 1 < s.lo + s.M && !sr) n.broken = true; }
        if (got) {
            MSig& m = n.m; int ph = s.ph, i = copyOf(a, j);
            if (ph == 1 && m.have[V] && wbeta(m.mj[V]) != o.beta) n.broken = true;
            if (ph == 1 && w.st == 4 && i >= 0) n.pG = m.pg;
            if (ph == 2 || ph == 10 || ph == 12) collect(m, n, w.alone);
            if (ph == 3) { if (idx == 0) propose(m, w.st, w.alone, s.lo < 0 ? -1 : 1); take(n, m, w.alone); }
            if (ph == 11 || ph == 13) { if (i >= 0) { Let& q = n.pr[ph == 11 ? RL : RR]; q.v = m.x[j]; q.ok = true; } }
            if (ph == 15 || ph == 17) { if (i >= 0 && !m.ok) { Let& q = n.pr[ph == 15 ? RL : RR]; q.v = special(T_NOB)[j]; q.ok = true; } }
            if (ph == 4 || ph == 14 || ph == 16) m.ok = m.ok && n.num == s.id && !n.broken;
            if (ph == 4 && idx == s.M - 1 && m.ok && w.alone) { Rec& q = rec(x - 2LL * a, o.start, o.beta); q.fin++; q.fs[w.st]++; }
            if (ph == 5) vote(n, w.alone);
            if (idx < s.M - 1) wake2.push_back(x + 2 * dir); else wake2.push_back(x);
            if (ph == 10 || ph == 14) if (a == Q - 1) wake2.push_back(x + 2);
            if (ph == 12 || ph == 16) if (a == 0) wake2.push_back(x - 2);
        }
        // extension: growing sweeps
        if (ext && n1 < A.G0) return false;
        if (n1 >= A.G0) for (int d : {1, -1}) {
            int sa = d > 0 ? A.E : 7 * A.E + A.L - 1, ds = d > 0 ? a - sa : sa - a; if (ds < 0) continue; i64 q = n1 - A.G0 - ds; if (q < 0 || q % (4LL * Q)) continue;
            GSig& g = n.g[d > 0]; bool ok = false;
            if (ds == 0) { if (sweptAt[x] == T * 2 + (d > 0)) continue; memset(g.seen, 0, sizeof g.seen); g.order = false; ok = true; }
            else { const Cell* p = d > 0 ? (sl ? l : nullptr) : (sr ? r : nullptr); if (p && p->g[d > 0].t == T) { g = p->g[d > 0]; ok = true; } }
            if (!ok) continue;
            g.t = T + 1; int i = copyOf(a, j);
            if (blk && i >= 0 && o.lt[O].ok && o.gOk && (j > 0 || typ0(o.lt[O].v) == (d > 0 ? T_ORDR : T_ORDL))) g.seen[i]++;
            if (a == (d > 0 ? 7 * A.E + A.L - 1 : A.E)) { int m = 0; for (int e = 0; e < 7; e++) m += g.seen[e] >= A.L; g.order = m >= 4; }
            if (ext) { n.lastSw = T + 1; n.noOrd = g.order ? 0 : n.noOrd + 1; }
            const Cell* nx = d > 0 ? r : l;
            if (nx) wake2.push_back(x + 2 * d);
            else if (g.order && (d > 0 ? (a >= Q - 1 && a + 1 <= 2 * Q - 1) : (a <= 0 && a - 1 >= -Q))) order(x, o, a + d, EXT, false);
        }
        if (ext && (n.noOrd >= 10 || T + 1 - n.lastSw > (i64)A.tau * Q)) return false;
        // (F)
        if (blk && n.cL + n.cR + (n.kind == PERM) >= A.D && T >= hold[x]) {
            int di = n.kind == PERM ? 0 : n.d;
            if (di + 1 <= A.R) { if (a < Q - 1 && !r && age % 20 == 0) order(x, o, a + 1, PROV, true); if (a > 0 && !l && age % 20 == 10) order(x, o, a - 1, PROV, true); }
        }
        return true;
    }
    vector<int> wake2;
    void order(int x, const Cell& o, int a, int kind, bool f) {
        Ord q; q.x = x; q.y = x + 2 * (a - o.addr); if (!in(q.y)) return; q.f = f; q.key = key(o, x);
        Cell& n = q.n; n.alive = true; n.addr = a; n.start = o.start; n.beta = o.beta; n.kind = kind; n.d = kind == PROV ? A.birthD : 0; n.lastSw = T + 1; ords.push_back(q);
    }

    // ------------------------------------------------------------ one step of the world
    void write(int x, const Isl& i, Rng& r);
    void checkScan(i64 org, i64 start, int beta, int q) {
        MSig m; m.clr(); for (int i = 1; i <= 7; i++) for (int j = 0; j < A.L; j++) { int x = (int)org + 2 * (i * A.E + j); if (in(x) && c[x].alive && c[x].start == start && c[x].beta == beta && c[x].addr == i * A.E + j) collect(m, c[x], true); }
        Word v; Rec& r = rec(org, start, beta);
        if (q == 2) { r.v4 = four(m, V, v) && typ(v) == T_WORD; if (r.v4) r.v = v; }
        else { r.w4 = four(m, W, v); if (r.w4) r.w = v; r.o4 = four(m, O, v); if (r.o4) r.o = v; }
    }
    void block(i64 org, i64 start, int beta, const Word& v, i64 t) {
        for (int a = 0; a < A.Q; a++) {
            int x = (int)org + 2 * a; if (!in(x)) continue; Cell k; k.addr = a; k.start = start; k.beta = beta; k.kind = PERM; k.cL = min(A.D, a); k.cR = min(A.D, A.Q - 1 - a); k.gOk = true; k.lastSw = t;
            int j, i = copyOf(a, j); if (i >= 0) { k.lt[V].v = v[j]; k.lt[V].ok = true; }
            if (c[x].alive && !(pol.win == 1 || rng.p(0.5))) continue;
            put(x, k, t); if (t > 0) meet(x, t);
        }
    }
    void run() {
        while (true) {
            i64 t = pq.empty() ? INF : max(pq.top().first, done + 1);
            for (auto& i : isl) { i64 u = max(i.t0, done + 1); if (u < i.t0 + A.s) t = min(t, u); }
            if (!jumps.empty()) t = min(t, max(jumps.top().first, done + 1));
            if (!ev.empty()) t = min(t, max(ev.top().t, done + 1));
            if (t >= Tend) break; T = t; done = T;
            while (!ev.empty() && ev.top().t <= T) {
                Ev e = ev.top(); ev.pop();
                if (e.type == 0 && c[e.a].alive && c[e.b].alive) { if (pol.win == 5) { unset(e.a, T); unset(e.b, T); } else unset(wins(e.a, e.b) ? e.b : e.a, T); }
                if (e.type == 1 && c[e.a].alive && disputed(e.a, key(c[e.a], e.a), T)) unset(e.a, T);
                if (e.type == 2 && c[e.a].alive && disputed(e.a, key(c[e.a], e.a), T)) { nobT[e.a] = T; around(e.a, T); }
                if (e.type == 3) { auto& q = inserts[e.a]; block(get<0>(q), get<1>(q), get<2>(q), get<3>(q), T); rec(get<0>(q), get<1>(q), get<2>(q)).fiat = true; lastDisp = T; }
            }
            while (!jumps.empty() && jumps.top().first <= T) { wake(jumps.top().second, T); jumps.pop(); }
            for (auto& i : isl) if (T >= i.t0 && T < i.t0 + A.s) { bump(T); Rng r(i.seed + (u64)(T - i.t0) * 7919); for (int q = 0; q < A.s; q++) write(i.x0 + 2 * q, i, r); for (int q = -4; q < 2 * A.s + 4; q++) wake(i.x0 + q, T); }
            bx.clear(); while (!pq.empty() && pq.top().first <= T) { auto p = pq.top(); pq.pop(); int x = p.second; if (wk[x] != p.first) continue; wk[x] = INF; if (c[x].alive) bx.push_back(x); }
            if (buf.size() < bx.size()) buf.resize(bx.size() + 64); bd.assign(bx.size(), 0); ords.clear(); wake2.clear(); scans.clear();
            for (size_t i = 0; i < bx.size(); i++) before(bx[i]);
            for (size_t i = 0; i < bx.size(); i++) bd[i] = law(bx[i], buf[i]);
            steps += bx.size();
            for (size_t i = 0; i < bx.size(); i++) {
                int x = bx[i]; if (!bd[i]) { unset(x, T + 1); continue; }
                Cell &o = c[x], &n = buf[i]; bool ch = o.cL != n.cL || o.cR != n.cR || o.d != n.d || o.kind != n.kind || o.start != n.start;
                o = n; if (ch) { wake(x - 2, T + 1); wake(x + 2, T + 1); wake(x, T + 1); }
            }
            for (auto& q : ords) {
                int y = q.y; Cell& k = c[y]; if (k.alive && key(k, y) == q.key && k.addr == q.n.addr) continue;
                bool dy = disputed(y, q.key, T + 1), dx = c[q.x].alive && disputed(q.x, q.key, T + 1); bool foe = k.alive || c[y - 1].alive || c[y + 1].alive;
                bool birth = !dy && !dx ? true : rng.p(pol.accept); i64 until = T + 1;
                if (!birth && q.f && foe) { back[q.x] = min(back[q.x] * 2, 1 << 14); i64 h = 20 * (1 + rng.below(back[q.x])); hold[q.x] = T + h; until = T + h; }
                stamp(y, q.key, until);
                if (foe) for (int d = -1; d <= 1; d++) if (c[y + d].alive) trouble(y + d, T + 1, until + A.cp);
                if (birth) { if (foe) back[q.x] = 1; put(y, q.n, T + 1); if (q.f) measure(y); meet(y, T + 1); }
            }
            for (int x : wake2) wake(x, T + 1);
            for (int x : bx) if (c[x].alive) resched(x);
            for (auto& q : scans) checkScan(get<0>(q), get<1>(q), get<2>(q), get<3>(q));
        }
    }
    i64 done = -1;
    int longest = 0, full = 0;  // full: the widest hole between permanent cells that was full of cells at some time
    void measure(int y) {
        int best = 1 << 20, reach[2] = {0, 0}; for (int e : {-1, 1}) { int x = y, a = c[y].addr; for (int q = 1; q < A.Q; q++) { const Cell &k = c[x], &m = c[x + 2 * e]; if (!m.alive || m.start != k.start || m.beta != k.beta || m.addr != a + e || !isBlk(m.addr)) break; x += 2 * e; a += e; if (m.kind == PERM) { best = min(best, q); reach[e > 0] = q; break; } } }
        if (best < 1 << 20) longest = max(longest, best);
        if (reach[0] && reach[1]) full = max(full, reach[0] + reach[1] - 1);
    }
};

// ---------------------------------------------------------------- what an island writes
static Word falseWord(Rng& r, int x, int beta) {
    if (x == O) { int k = (int)r.below(3); return k == 0 ? special(T_NOORD) : pack(k == 1 ? T_ORDL : T_ORDR, beta, (int)r.below(1000), r.below(1000), r.next()); }
    if (x == W && r.p(0.3)) return special(T_DEAD);
    if ((x == RL || x == RR) && r.p(0.5)) return special(T_NOB);
    return pack(T_WORD, r.p(0.2) ? 1 - beta : beta, (int)r.below(1000), r.below(1000), r.next());
}
void World::write(int x, const Isl& i, Rng& r) {
    if (!in(x)) return; int pat = i.pat; if (pat == 10) pat = (int)r.below(10); Rng q(i.seed * 31 + 5);
    Cell& k = c[x];
    auto fresh = [&](int org, i64 start, int beta) {
        if ((x - org) & 1) org++;
        Cell n; n.addr = (x - org) / 2; n.start = start; n.beta = beta; n.kind = isBlk(n.addr) ? PERM : EXT; n.cL = n.cR = A.D; n.lastSw = T; n.gOk = true; n.num = r.p(0.5) ? when(max<i64>(0, T - start)).pi * 2 : -1;
        int j, c7 = copyOf(n.addr, j); if (c7 >= 0) for (int y = 0; y < NL; y++) { n.lt[y].v = falseWord(q, y, beta)[j]; n.lt[y].ok = r.p(0.8); }
        n.tL = r.p(0.5) ? A.N : 0; if ((x >= org || (org - x) % 2 == 0) && (isBlk(n.addr) || isExt(n.addr))) { put(x, n, T); meet(x, T); }
    };
    int f = x - W0; f = f >= 0 ? f / (2 * A.Q) : -((-f + 2 * A.Q - 1) / (2 * A.Q)); int lat = W0 + f * 2 * A.Q; i64 st0 = T / A.U * A.U;
    switch (pat) {
        case 0: unset(x, T); break;
        case 1: if (r.p(0.4)) unset(x, T); else fresh(lat + (int)(r.below(3) - 1) * 2 * A.Q, r.p(0.7) ? st0 : T - r.below(A.U), r.p(0.8) ? 0 : 1); break;
        case 2: if (k.alive) { int j, c7 = copyOf(k.addr, j); if (c7 >= 0) { u64 mask = q.next(); for (int y = 0; y < NL; y++) { Word f = falseWord(q, y, k.beta); if (mask >> y & 1) { k.lt[y].v = f[j]; k.lt[y].ok = !(mask >> 8 & 1); } if (mask >> (y + 16) & 1) { k.ty[y].clr(); for (int z = 0; z < A.N; z++) k.ty[y].add(f[j]); } } if (mask >> 30 & 1) k.gOk = !k.gOk; } } break;
        case 3: if (k.alive) {
            if (k.m.t == T) { MSig& m = k.m; m.ok = r.p(0.8); m.pg = r.p(0.7); m.pl = r.p(0.7); for (int y = 0; y < NL; y++) { Word f = falseWord(q, y, k.beta); m.x = f; m.mj[y] = f; m.have[y] = r.p(0.8); for (int e = 0; e < 7; e++) { m.w[y][e][0] = f[0]; m.w[y][e][1] = f[1]; m.seen[y][e] = A.L; } } }
            for (int d = 0; d < 2; d++) if (k.g[d].t == T) { k.g[d].order = !k.g[d].order; for (int e = 0; e < 7; e++) k.g[d].seen[e] = k.g[d].order ? A.L : 0; } } break;
        case 4: if (k.alive) { k.low = T - r.below(3 * A.D); k.noOrd = 9; k.lastSw = T - (i64)A.tau * A.Q + 1 + r.below(A.Q); k.broken = r.p(0.5); if (isBlk(k.addr)) k.kind = r.p(0.5) ? PERM : PROV; k.cL = (int)r.below(A.D + 1); k.cR = (int)r.below(A.D + 1); k.d = (int)r.below(A.R + 2); } break;
        case 5: fresh(lat - 2 * A.Q, st0, 0); break;
        case 6: fresh(lat + 2 * A.Q, st0, 0); break;
        case 7: fresh(lat, st0, 0); break;
        case 8: fresh(lat + (int)q.below(A.Q) * 2 + 1 - A.Q, T - q.below(A.U), (int)q.below(2)); break;
        case 9: if (k.alive) { k.tL = r.p(0.5) ? A.N : 0; k.tG = r.p(0.5) ? A.N : 0; k.num = r.p(0.5) ? when(max<i64>(0, T - k.start)).pi * 2 : -1; for (auto& p : k.pr) p.ok = r.p(0.5); k.pL = r.p(0.5); } break;
    }
}

// ---------------------------------------------------------------- A0-A3 for the big cells
struct Report { int longest = 0, judged = 0, covered = 0, births = 0, deaths = 0, disp = 0, bad = 0, minLeft = 1 << 20, living = 0; vector<string> text; u64 digest = 0; };
static Report judge(const World& w, i64 warm) {
    Report R; vector<const Rec*> L; map<RK, const Rec*> M;
    for (auto& p : w.recs) { const Rec& r = p.second; if (r.v4 && r.fin > 0) { L.push_back(&r); M[p.first] = &r; } R.digest = mix(R.digest ^ (u64)r.org * 31 ^ (u64)r.start ^ (u64)r.fin * 1009 ^ (r.v4 ? r.v[1] : 7) ^ (r.o4 ? r.o[1] + r.o[0] : 9)); }
    R.living = (int)L.size(); const i64 Q2 = 2LL * A.Q, U = A.U;
    auto live = [&](i64 org, i64 st, int b) -> const Rec* { auto i = M.find(RK(org, st, b)); return i == M.end() ? nullptr : i->second; };
    auto dispBody = [&](i64 org, i64 st, int b, i64 from, i64 to) {
        for (const Rec* d : L) {
            if (d->start >= to || d->start + U <= from) continue; bool ph = World::md(d->start - st, U) == 0 && d->beta == b;
            if (llabs(d->org - org) < Q2 && !(d->org == org && ph)) return true;
            if (d->o4 && (typ(d->o) == T_ORDL || typ(d->o) == T_ORDR)) { i64 y = d->org + (typ(d->o) == T_ORDR ? Q2 : -Q2); if (llabs(y - org) < Q2 && !(y == org && ph)) return true; }
        }
        return false;
    };
    auto disp = [&](const Rec* r) { return dispBody(r->org, r->start, r->beta, r->start - A.cp * U, r->start + U); };
    auto reads = [&](const Rec* r, int side) { vector<Word> v; bool edge = World::md(r->start, U) == 0 && r->beta == 0 && r->org == (side < 0 ? w.W0 : w.W0 + Q2 * (w.blocks - 1)); if (edge) { v.push_back(special(T_WALL)); return v; } const Rec* p = live(r->org + side * Q2, r->start, r->beta); if (p) v.push_back(p->v); if (!p || disp(p)) v.push_back(special(T_NOB)); return v; };
    auto say = [&](const char* ax, const Rec* r, const char* why) { R.bad++; char b[300]; snprintf(b, sizeof b, "%s org=%lld start/U=%.4f beta=%d fin=%d: %s", ax, (long long)(r->org - w.W0), (double)r->start / (double)U, r->beta, r->fin, why); R.text.push_back(b); };
    for (const Rec* r : L) {
        if (r->start < warm || r->start + 2 * U > w.Tend) continue; bool hit = false;
        for (auto& q : w.inserts) if (get<1>(q) >= r->start && get<1>(q) < r->start + U && llabs(get<0>(q) - r->org) < Q2) hit = true;
        if (hit) { R.covered++; continue; }  // in this period a foreign block was put on this body by hand; no axiom speaks about that
        R.judged++; bool d = disp(r); R.disp += d;
        vector<Word> a = reads(r, -1), b = reads(r, 1); const Rec* nx = live(r->org, r->start + U, r->beta); bool okA1 = false, dead = false, always[2] = {true, true};
        const Rec* nb[2] = {live(r->org - Q2, r->start, r->beta), live(r->org + Q2, r->start, r->beta)}; bool okO = !r->o4;
        for (auto& x : a) for (auto& y : b) { Big g = big(r->v, x, y); if (typ(g.w) == T_DEAD) dead = true; if (nx && g.w == nx->v) okA1 = true; if (r->o4 && g.o == r->o) okO = true; if (typ(g.o) != T_ORDL) always[0] = false; if (typ(g.o) != T_ORDR) always[1] = false; }
        if (!okO) say("A3", r, "an unlawful order");
        if (nx && !okA1) { bool born = false; for (int q = 0; q < 2; q++) if (nb[q] && nb[q]->o4 && typ(nb[q]->o) == (q ? T_ORDL : T_ORDR) && ordered(nb[q]->o) == nx->v) born = true; if (!born) say("A1", r, "the next state is not lawful"); }
        if (!nx) { if (dead) R.deaths++; else if (!d) { const Rec* pv = live(r->org, r->start - U, r->beta); if (!(pv && disp(pv))) say("A2", r, "dies undisputed and against the law"); } }
        for (int q = 0; q < 2; q++) if (always[q] && !d) {
            i64 y = r->org + (q ? Q2 : -Q2); bool free = !dispBody(y, r->start, r->beta, r->start - A.cp * U, r->start + U) && !live(y, r->start, r->beta); if (y < 2 * A.Q || y + Q2 > w.X - 4 * A.Q + Q2) continue;
            if (free) { const Rec* n = live(y, r->start + U, r->beta); if (!n) say("A3", r, "an ordered big cell is not born on a free body"); else R.births++; }
        }
        const Rec* pv = live(r->org, r->start - U, r->beta);
        if (!pv && !r->fiat && r->start >= warm + U) { bool ok = false; for (int q = -1; q <= 1; q += 2) { const Rec* p = live(r->org - q * Q2, r->start - U, r->beta); if (p && p->o4 && typ(p->o) == (q > 0 ? T_ORDR : T_ORDL) && ordered(p->o) == r->v) ok = true; } if (!ok) say("A3", r, "lives without a lawful order"); }
        if (!d && pv && nx) for (int s = 1; s <= 39; s++) { R.minLeft = min(R.minLeft, r->fs[s]); if (r->fs[s] < A.N - 3) say("Step 1", r, ("only " + to_string(r->fs[s]) + " passes in stage " + to_string(s)).c_str()); }
    }
    for (size_t i = 0; i < L.size(); i++) for (size_t j = i + 1; j < L.size(); j++) {  // A0
        const Rec *a = L[i], *b = L[j]; if (llabs(a->org - b->org) >= Q2 || a->start < warm || b->start < warm) continue;
        if (a->org == b->org && World::md(a->start - b->start, U) == 0 && a->beta == b->beta) continue;
        i64 ov = min(a->start, b->start) + U - max(a->start, b->start); if (ov <= 0) continue; i64 sum = 0;
        for (const Rec* x : L) for (const Rec* y : L) if (x->org == a->org && x->beta == a->beta && World::md(x->start - a->start, U) == 0 && y->org == b->org && y->beta == b->beta && World::md(y->start - b->start, U) == 0) { i64 o = min(x->start, y->start) + U - max(x->start, y->start); if (o > 0) sum += o; }
        if (sum > 6 * U) say("A0", a, "lives together with an overlapping big cell for more than 6 periods");
    }
    return R;
}

// ---------------------------------------------------------------- scenarios
struct Config { u64 seed; int scen; vector<Isl> isl; i64 periods; };
static const char* SC[5] = {"full row", "missing big cells", "deaths by law", "foreign block", "junk at the start"};
static Isl randomIsland(Rng& r, int blocks, i64 periods, int W0) {
    Isl i; i.seed = r.next(); i.pat = (int)r.below(11); int b = (int)r.below(blocks); i64 p = 1 + r.below(max<i64>(1, periods - 3)); static const int fav[10] = {1, 2, 4, 8, 12, 13, 20, 21, 38, 39};
    int st = r.p(0.7) ? fav[r.below(10)] : 1 + (int)r.below(39); i64 n = stageStart(st); i64 len = (st < 20 ? A.N : 2 * A.N); i64 pass = r.below(len); i64 t;
    int where = (int)r.below(6), addr;
    if (r.p(0.2)) t = r.p(0.5) ? -r.below(2 * A.s) : r.below(A.s); else { t = pass * A.P + (r.p(0.8) ? r.below(12LL * A.Q) : r.below(A.P)); }
    if (st == 39 && r.p(0.3)) t = (r.p(0.5) ? 1 : 2) * (i64)A.N * A.P - r.below(3 * A.s) - (r.p(0.5) ? 0 : A.P);
    if (st >= 13 && r.p(0.3)) t = r.below(6) * A.P + r.below(A.P);  // while an extension grows
    n = max<i64>(0, n + t); if (n >= A.U) n = A.U - 1 - r.below(3);
    When w = when(n); Slot s = slot(w);
    if (where == 0 && s.on) { addr = dirOf(s.ph) > 0 ? s.lo + s.idxDue : s.lo + s.M - 1 - s.idxDue; addr += dirOf(s.ph) > 0 ? 0 : 1 - A.s; }
    else if (where == 1 && n >= A.G0) { i64 q = (n - A.G0) % (4LL * A.Q); bool d = r.p(0.5); addr = d ? A.E + (int)q : 7 * A.E + A.L - 1 - (int)q; if (addr >= 2 * A.Q || addr < -A.Q) addr = (int)r.below(A.Q); }
    else if (where == 2) addr = (1 + (int)r.below(7)) * A.E - (int)r.below(2);
    else if (where == 3) addr = -(int)r.below(2 * A.s) + (r.p(0.5) ? 0 : A.Q);
    else if (where == 4) addr = (r.p(0.5) ? 2 * A.Q : -A.Q) - (int)r.below(2 * A.s) + A.s;
    else addr = (int)r.below(A.Q);
    i.t0 = p * A.U + n; i.x0 = W0 + 2 * (b * A.Q + addr) + (r.p(0.1) ? 1 : 0); return i;
}
static bool apart(const Isl& a, const Isl& b) { i64 dt = llabs(a.t0 - b.t0) - A.s, dx = llabs((i64)a.x0 - b.x0) - 2 * A.s; return dt >= 3 * A.U || dx >= 6LL * A.Q; }
static Config randomConfig(u64 seed, int blocks, bool foreign = false) {
    Config c; Rng r(seed); c.seed = seed; c.periods = 14; int k = (int)r.below(10); c.scen = k < 3 ? 0 : k < 7 ? 1 : 2; if (foreign) { c.scen = k < 7 ? 3 : 4; c.periods = c.scen == 3 ? 9 : 7; return c; }
    for (int tr = 0; tr < 40; tr++) { Isl i = randomIsland(r, blocks, c.periods, A.W0()); bool ok = true; for (auto& j : c.isl) ok = ok && apart(i, j); if (ok) c.isl.push_back(i); }
    return c;
}
static Report play(const Config& cf, int blocks, bool skip, u64* steps = nullptr) {
    World w(blocks, cf.periods, cf.seed ^ 0xabcdef, skip); Rng r(cf.seed + 77); g_deaths = cf.scen == 2 || (cf.scen == 3 && r.p(0.5)); i64 warm = 0;
    int pw = (int)r.below(6); w.pol = {pw, (double)r.below(5) / 4, r.p(0.5) ? 0.2 : 0.0, r.p(0.5) ? 0.1 : 0.0}; w.isl = cf.isl;
    for (int b = 0; b < blocks; b++) { if (cf.scen == 1 && b > 0 && r.p(0.35)) continue; w.block(w.W0 + 2LL * A.Q * b, 0, 0, pack(T_WORD, 0, 100 + b, 10, mix(cf.seed * 100 + b)), 0); }
    if (cf.scen == 3) { i64 org = w.W0 + A.Q + r.below(2LL * A.Q * (blocks - 2)); i64 t = A.U + r.below(A.U); int be = r.p(0.3); w.inserts.push_back(make_tuple(org, t, be, pack(T_WORD, be, 500, 20 + r.below(2), r.next()))); w.ev.push({t, 3, 0, 0}); }
    if (cf.scen == 4) { warm = 3 * A.U; int n = 30 + (int)r.below(200); for (int q = 0; q < n; q++) { int x = w.W0 + (int)r.below(2LL * A.Q * blocks), len = (int)r.below(3 * A.D); Isl i{0, x, 1, r.next()}; w.T = 0; Rng z(i.seed); for (int e = 0; e < len; e++) w.write(x + 2 * e, i, z); } for (int x = 2; x < w.X - 2; x++) if (w.c[x].alive && w.c[x + 1].alive) w.unset(x + 1, 0); }
    w.run(); if (steps) *steps = w.steps; Report R = judge(w, warm); R.longest = w.longest; return R;
}
// A single block with one hole of g cells, no island. By the law the hole closes exactly if g <= 2R, and no provisional
// cell is farther than R from the permanent ones. With the starting value 0 this must fail, or the test is blind.
static int gapTest(u64 seed, double secs) {
    auto t0 = chrono::steady_clock::now(); int wrong[2] = {0, 0}, far[2] = {0, 0}, widest[2] = {0, 0}, fullest[2] = {0, 0}, runs = 0; Rng r(seed);
    printf("FORECAST: starting value R: hole of g cells closes exactly if g <= 2R = %d, longest run R = %d. Starting value 0: runs longer than 1.5R, and holes wider than 2R are full for a time\n", 2 * A.R, A.R);
    for (int g = 1; g <= 6 * A.R && chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs; g++) for (int rep = 0; rep < 3; rep++) {
        if (A.R > 48 && g % (A.R / 16) && abs(g - 2 * A.R) > 2) continue;
        int a = 2 * A.D + (int)r.below(A.Q - g - 4 * A.D); runs++;
        for (int z = 0; z < 2; z++) {
            A.birthD = z ? 0 : A.R; World w(1, 1, seed + g, true); w.Tend = 60LL * A.Q; w.block(w.W0, 0, 0, pack(T_WORD, 0, 100, 10, 1), 0);
            for (int e = a; e < a + g; e++) w.unset(w.W0 + 2 * e, 0);
            for (auto& q : w.st) q = World::St{{-INF, -INF}, {0, 0}};
            w.lastDisp = -INF; w.run(); int n = 0; for (int e = 0; e < A.Q; e++) n += w.c[w.W0 + 2 * e].alive; bool closed = n == A.Q;
            wrong[z] += closed != (g <= 2 * A.R); far[z] = max(far[z], w.longest); fullest[z] = max(fullest[z], w.full); if (closed) widest[z] = max(widest[z], g);
        }
    }
    A.birthD = A.R;
    for (int z = 0; z < 2; z++) printf("starting value %s: %d holes, wrong outcomes %d, longest run %d, widest hole closed at the end %d, widest hole full at some time %d\n", z ? "0" : "R", runs, wrong[z], far[z], widest[z], fullest[z]);
    bool good = wrong[0] == 0 && far[0] == A.R, sees = 2 * far[1] > 3 * A.R;  // the rule in README.md; up to the second run this also asked for wrong[1] > 0
    printf("SUMMARY gap: the law with R %s; the mistake 0 %s, violations %d\n", good ? "behaves as forecast" : "DOES NOT behave as forecast", sees ? "is seen" : "IS NOT SEEN: the test is blind", (good ? 0 : 1) + (sees ? 0 : 1));
    return good && sees ? 0 : 1;
}

int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "random"; u64 seed = argc > 2 ? strtoull(argv[2], 0, 10) : 1; double secs = argc > 3 ? atof(argv[3]) : 60; int s = argc > 4 ? atoi(argv[4]) : 3; int blocks = argc > 5 ? atoi(argv[5]) : 7;
    A = mode == "validate" ? Par(s, 8, 80) : mode == "foreign" ? Par(s, 24, 100) : Par(s, 24); A.check(); auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    printf("mode %s seed %llu blocks %d\nFORECAST (written before the first run): no violation of A0-A3 and at most 3 lost passes per stage\n", mode.c_str(), (unsigned long long)seed, blocks); fflush(stdout);
    if (argc > 6 && string(argv[6]) == "0") { A.birthD = 0; printf("STARTING VALUE 0 ON PURPOSE\n"); }
    if (mode == "gap") return gapTest(seed, secs);
    int longest = 0; i64 runs = 0, judged = 0, covered = 0, births = 0, deaths = 0, disp = 0, bad = 0, shown = 0, isl = 0; int minLeft = 1 << 20; u64 total = 0; i64 per[5] = {0}, badper[5] = {0};
    auto count = [&](const Config& c, const Report& r) {
        runs++; per[c.scen]++; judged += r.judged; covered += r.covered; births += r.births; deaths += r.deaths; disp += r.disp; bad += r.bad; badper[c.scen] += r.bad > 0; isl += (i64)c.isl.size(); minLeft = min(minLeft, r.minLeft); longest = max(longest, r.longest);
        if (r.bad && shown < 30) { shown++; printf("VIOLATION seed %llu scenario \"%s\" islands %zu\n", (unsigned long long)c.seed, SC[c.scen], c.isl.size()); for (size_t i = 0; i < r.text.size() && i < 6; i++) printf("   %s\n", r.text[i].c_str()); for (auto& i : c.isl) printf("   island pattern %d at period %.6f place %.4f blocks, seed %llu\n", i.pat, (double)i.t0 / (double)A.U, (double)(i.x0 - A.W0()) / (2.0 * A.Q), (unsigned long long)i.seed); fflush(stdout); }
    };
    if (mode == "validate") {  // the fast way and the slow way must give the same history
        while (el() < secs) { Config c = randomConfig(seed++, 4); c.periods = 5; u64 a, b; Report x = play(c, 4, true, &a), y = play(c, 4, false, &b); printf("seed %llu scenario %d, %zu islands: %s (%llu and %llu cell steps) %d judged, %.0f s\n", (unsigned long long)c.seed, c.scen, c.isl.size(), x.digest == y.digest ? "same" : "DIFFERENT", (unsigned long long)a, (unsigned long long)b, x.judged, el()); fflush(stdout); runs++; bad += x.digest != y.digest; }  // violations do not count here: the passes are too short
    } else if (mode == "search") {  // hill climbing: fewest finished passes in an undisputed big cell
        Rng r(seed); while (el() < secs) {
            Config best = randomConfig(r.next() >> 1, blocks); if (best.scen > 2) continue; Report b = play(best, blocks, true); count(best, b); int stale = 0;
            while (el() < secs && stale < 40 && !b.bad) { Config c = best; if (c.isl.empty()) break; size_t k = (size_t)r.below((i64)c.isl.size()); Isl& i = c.isl[k];
                switch (r.below(5)) { case 0: i.t0 += r.below(2 * A.P) - A.P; break; case 1: i.x0 += (int)r.below(41) - 20; break; case 2: i.seed = r.next(); break; case 3: i.pat = (int)r.below(11); break; default: i = randomIsland(r, blocks, c.periods, A.W0()); }
                if (i.t0 < 1) continue; bool ok = true; for (size_t q = 0; q < c.isl.size(); q++) if (q != k) ok = ok && apart(i, c.isl[q]); if (!ok) { stale++; continue; }
                Report x = play(c, blocks, true); count(c, x); if (x.bad || x.minLeft <= b.minLeft) { if (x.minLeft < b.minLeft) stale = 0; else stale++; best = c; b = x; } else stale++; } }
    } else while (el() < secs) { Config c = randomConfig(seed++, blocks, mode == "foreign"); u64 st; Report r = play(c, blocks, true, &st); total += st; count(c, r); if (runs <= 3) { printf("run %lld: scenario %d, %llu cell steps, %d living big cells, %.1f s\n", (long long)runs, c.scen, (unsigned long long)st, r.living, el()); fflush(stdout); } }
    printf("SUMMARY %s: runs %lld, islands %lld, big steps judged %lld (disputed %lld), births %lld, lawful deaths %lld, fewest finished passes of %d in an undisputed big cell: %d, violations %lld\n", mode.c_str(), (long long)runs, (long long)isl, (long long)judged, (long long)disp, (long long)births, (long long)deaths, A.N, minLeft == 1 << 20 ? -1 : minLeft, (long long)bad);
    printf("  longest run of provisional cells: %d (R = %d, with an island at most about 2R + S2 = %d)\n", longest, A.R, 2 * A.R + A.S2);
    printf("  big steps not judged, because a foreign block was put on the body by hand in that period: %lld\n", (long long)covered);
    for (int i = 0; i < 5; i++) printf("  %-20s runs %lld, with violations %lld\n", SC[i], (long long)per[i], (long long)badper[i]);
    return bad ? 1 : 0;
}
