# Second reading of the upper bound kappa(SL_2(Z), {u,l}) <= 1/23. Written from the text of (a)-(f) alone.
# Part A: a closed finite set from the trees of (e) and the chains of (c); s and r are explicit permutations; u = s r, l = s^-1 r^-1.
# Part B: the formulas of (d), (e) and the chain conditions for larger L, at random parameters.
# usage: closed_example.py L N g_1 ... g_(L-1)      or      closed_example.py formulas
import sys
from random import Random
from collections import Counter, defaultdict
from itertools import product
rnd = Random(20261216)
Q = 4096                                   # eta = 1, unit distance = 16 L^2 Q, delta = 1/(8L) of it = 2LQ

def falling(c1, c2, c3, c4):
    assert c1 < c2 < c3 < c4
    return (c4, c3, c2, c1)                # values at y, sy, zy, s^-1 y
def climbing_street(a1, a2, a3, a4):       # the streets a, b of (c)
    assert a1 < a2 < a3 < a4
    return (a1, a2, a4, a3)
def end(v, want):                          # which point w of the street has (h(w), h(sw), h(zw), h(s^-1 w)) = want ?
    k = [k for k in range(4) if tuple(v[(k + m) % 4] for m in range(4)) == want]
    assert len(k) == 1
    return k[0]

def tree_data(L, a, x, W):                 # a[1..L-1]; q[1..L+1], p[0..L] in units, exactly the formulas of (e)
    B = L + 1
    p = {0: x, L: W}; q = {L + 1: x, 1: -W}
    for i in range(1, L): p[i] = x + i * B ** a[1]
    q[L] = x - B ** a[1]
    for i in range(2, L): q[i] = p[i] - B ** a[L + 1 - i]
    line = [q[i] for i in range(1, L + 1)] + [x] + [p[i] for i in range(1, L + 1)]
    assert all(t - s >= 1 for s, t in zip(line, line[1:]))
    M = {L: (q[L] + B ** a[1], q[L] + L * B ** a[1])}                # the formulas for the middles
    M[L - 1] = (p[L - 1] - L * B ** a[1], p[L - 1] - B ** a[1])
    for i in range(1, L - 1): M[i] = (p[i] + B ** a[1] - B ** a[L - i], p[i] - B ** a[1])
    assert all(M[i] == (q[i + 1], p[i - 1]) for i in range(1, L + 1))
    return q, p
def tree_streets(L, q, p):                 # leaves and nodes N_i of (d), scaled
    U = 16 * L * L * Q; de = U // (8 * L); x = p[0] * U
    q = {i: t * U for i, t in q.items()}; p = {i: t * U for i, t in p.items()}
    leaf = {i: (q[i] - de, q[i + 1] - 2 * de, p[i - 1] + 2 * de, p[i] + de) for i in range(1, L + 1)}
    node = {i: (q[i] - 3 * de // 2, x - de - i * de // (2 * L), p[i - 1] + 3 * de // 2, p[L] + (2 * L + 1 - i) * de) for i in range(1, L)}
    node[L] = leaf[L]
    return leaf, node, q, p
def chain_streets(q, p, cs):               # cs = falling streets (c1..c4), highest middle first
    n = len(cs)
    for c in cs: assert c[0] < q < c[1] < c[2] < p < c[3]
    for c, d in zip(cs, cs[1:]): assert d[2] < c[1]                   # disjoint middles
    a = []
    for t in range(n + 1):
        hi = p if t == 0 else cs[t - 1][1]
        lo = q + 2 * n + 2 if t == n else cs[t][2]
        assert hi - lo >= 2
        a.append((q + t, q + 2 * n + 1 - t, (lo + hi) // 2, p + t))
    return a
def split_places(d, e, f):
    return [(falling(*d), (d[0], d[3], d[2], d[1])), (falling(*e), (e[1], e[0], e[3], e[2])), (falling(*f), (f[2], f[1], f[0], f[3]))]
def sink_places(a, b, c):
    return [(climbing_street(*a), (a[0], a[1], a[3], a[2])), (climbing_street(*b), (b[2], b[0], b[1], b[3])), (falling(*c), (c[3], c[2], c[1], c[0]))]
def local_count(P):                        # the 12 steps from the values alone
    R = F = 0
    for j in range(3):
        for m, (x, y) in product((1, 2), ((0, 1), (2, 3))):           # from i or i'; j+1 keeps the prime, j-1 changes it
            o = P[(j + m) % 3][y if m == 1 else 4 - y]
            R += o > P[j][x]; F += o < P[j][x]
    return R, F

def formulas():
    done = Counter()
    for L in range(2, 9):
        B = L + 1
        for _ in range(12):
            for i in range(1, L + 1):
                j = L - i if i < L else 1
                low = [0]                                              # differences a_m - a_1 for m <= j
                for m in range(2, j + 1): low.append(low[-1] + rnd.randint(1, 3))
                step = low[-1] + 1; n = rnd.randint(1, 9); first = rnd.randint(0, 4)
                a1s = [first + step * t for t in range(n)]
                top = a1s[-1] + low[-1]; high = []
                for m in range(j + 1, L): top += rnd.randint(1, 3); high.append(top)
                anchor = rnd.randint(-50, 50); W = B ** (top + 3) + 1000
                cs, qp = [], set()
                for a1 in a1s:
                    a = [None] + [a1 + t for t in low] + high
                    assert len(a) == L and all(s < t for s, t in zip(a[1:], a[2:]))
                    x = anchor - i * B ** a1 if i < L else anchor + B ** a1
                    q, p = tree_data(L, a, x, W); leaf, node, qs, ps = tree_streets(L, q, p)
                    for t in range(1, L):
                        P = split_places(leaf[t], node[t], node[t + 1])
                        for v, w in P: end(v, w)
                        assert local_count([w for v, w in P]) == (1, 11); done['splittings L=%d' % L] += 1
                    cs.append(leaf[i]); qp.add((qs[i], ps[i]))
                assert len(qp) == 1
                (q0, p0), = qp; cs.sort(key=lambda c: -c[1]); st = chain_streets(q0, p0, cs)
                for t in range(1, n + 1):
                    P = sink_places(st[t], st[t - 1], cs[t - 1])
                    for v, w in P: end(v, w)
                    assert local_count([w for v, w in P]) == (0, 12); done['absorbing L=%d' % L] += 1
    print('all splittings (1,11), all absorbing crossings (0,12):', dict(done))

def build(L, N, g, copies, best):
    B = L + 1; assert len(g) == L - 1
    amax = sum(g); W = N + (L + 2) * B ** (amax + 1)
    streets, crossings = [], []            # a crossing = (type, three pairs (street, slot of the point r^j y))
    def new(v): streets.append(v); return len(streets) - 1
    free = []; trees = chains = 0
    for copy in range(copies):
        family = defaultdict(list)
        for ds in product(*[range(1, t + 1) for t in g[:-1]]):
            for top in range(sum(g[:-1]) + 1, sum(g[:-1]) + g[-1] + 1):
                a = [None] * L; a[L - 1] = top
                for m in range(L - 2, 0, -1): a[m] = a[m + 1] - ds[m - 1]
                assert a[1] >= 0
                for x in range(1, N + 1):
                    trees += 1
                    q, p = tree_data(L, a, x, W); leaf, node, qs, ps = tree_streets(L, q, p)
                    ln = {i: new(falling(*leaf[i])) for i in leaf}
                    nn = {i: new(falling(*node[i])) for i in range(1, L)}; nn[L] = ln[L]
                    for i in range(1, L):
                        want = [w for v, w in split_places(leaf[i], node[i], node[i + 1])]
                        ids = [ln[i], nn[i], nn[i + 1]]
                        crossings.append(('splitting', [(e, end(streets[e], w)) for e, w in zip(ids, want)]))
                    c = node[1]; free.append((nn[1], end(streets[nn[1]], (c[0], c[3], c[2], c[1]))))
                    for i in range(1, L + 1):
                        if i < L:
                            j = L - i
                            key = (i, p[i], tuple(a[j + 1:]), tuple(a[m] - a[1] for m in range(1, j + 1)), a[1] % (a[j] - a[1] + 1))
                        else: key = (L, q[L], tuple(a[2:]))
                        family[key].append((leaf[i], ln[i], qs[i], ps[i]))
        for key, fam in family.items():
            chains += 1
            assert len({f[2:] for f in fam}) == 1
            fam.sort(key=lambda f: -f[0][1]); q0, p0 = fam[0][2:]
            st = chain_streets(q0, p0, [f[0] for f in fam]); sn = [new(climbing_street(*t)) for t in st]
            for t in range(1, len(fam) + 1):
                want = [w for v, w in sink_places(st[t], st[t - 1], fam[t - 1][0])]
                crossings.append(('absorbing', [(e, end(streets[e], w)) for e, w in zip([sn[t], sn[t - 1], fam[t - 1][1]], want)]))
            free += [(sn[0], 0), (sn[-1], 3)]
    assert len(free) == trees + 2 * chains and len(free) % 3 == 0, len(free) % 3
    vals = lambda e, k: tuple(streets[e][(k + m) % 4] for m in range(4))
    if not best: rnd.shuffle(free)
    for t in range(0, len(free), 3):
        tr = free[t:t + 3]
        if best:                                                       # best way to turn and to order three given ends
            opts = [[(tr[x][0], (tr[x][1] + 2 * f) % 4) for x, f in zip(o, fl)] for o in ((0, 1, 2), (0, 2, 1)) for fl in product((0, 1), repeat=3)]
            tr = min(opts, key=lambda c: local_count([vals(*w) for w in c])[0])
        crossings.append(('closing', tr))
    # the permutations. Point number: 6 v + 2 j + e is z^e r^j y at the crossing v
    n = 6 * len(crossings); where = {}; r = [0] * n; z = [0] * n; kind = [None] * n
    for v, (ty, pl) in enumerate(crossings):
        for j, (e, k) in enumerate(pl):
            for f in (0, 1):
                pt = 6 * v + 2 * j + f
                r[pt] = 6 * v + 2 * ((j + 1) % 3) + f; z[pt] = 6 * v + 2 * j + 1 - f; kind[pt] = ty
                slot = (e, (k + 2 * f) % 4); assert slot not in where; where[slot] = pt
    assert n == 4 * len(streets) == len(where)                         # every street end used exactly once
    s = [0] * n; h = [0] * n
    for (e, k), pt in where.items(): s[pt] = where[e, (k + 1) % 4]; h[pt] = streets[e][k]
    mul = lambda f, g: [f[t] for t in g]                               # (f g)(x) = f(g(x))
    def inv(f):
        g = [None] * n
        for x, y in enumerate(f): g[y] = x
        assert None not in g
        return g
    one = list(range(n)); s2 = mul(s, s); r2 = mul(r, r)
    assert mul(s2, s2) == one and mul(r2, r) == one and s2 == z and mul(s2, r) == mul(r, s2) and mul(s2, s) == mul(s, s2)
    assert all(s2[x] != x and r[x] != x for x in one)
    u = mul(s, r); l = mul(inv(s), inv(r)); li = inv(l)
    assert mul(mul(u, li), u) == inv(s) == mul(mul(li, u), li)        # u l^-1 u = l^-1 u l^-1 = s^-1, as for the matrices
    cnt = defaultdict(Counter)
    for x in one:
        for m in (u, l):
            d = h[m[x]] - h[x]; cnt[kind[x]]['rise' if d > 0 else 'fall' if d < 0 else 'flat'] += 1
    R = sum(c['rise'] for c in cnt.values()); F = sum(c['fall'] for c in cnt.values())
    num = Counter(ty for ty, _ in crossings)
    print('L', L, 'N', N, 'g', g, 'copies', copies, 'closing', 'best turn' if best else 'at random', '| points', n, 'trees', trees, 'chains', chains)
    for ty in num: print('   %-9s crossings %6d  rises %6d  falls %6d  flat %d' % (ty, num[ty], cnt[ty]['rise'], cnt[ty]['fall'], cnt[ty]['flat']))
    assert (cnt['splitting']['rise'], cnt['splitting']['fall']) == ((L - 1) * trees, 11 * (L - 1) * trees)
    assert (cnt['absorbing']['rise'], cnt['absorbing']['fall']) == (0, 12 * L * trees)
    bound = ((L - 1) + 4 + 8 * chains / trees) / (11 * (L - 1) + 12 * L)
    cb = sum((N + L * B ** amax) * (1 + sum(g[:j - 1])) / g[j - 1] for j in [L - i for i in range(1, L)] + [1]) / N
    print('   rises/falls = 1/%.3f, bound of (f) = 1/%.3f, C/T = %.3f <= %.3f = bound of (e)' % (F / R, 1 / bound, chains / trees, cb))
    assert 23 * R > F and R / F <= bound and chains / trees <= cb

if sys.argv[1] == 'formulas': formulas()
else:
    L, N, *g = map(int, sys.argv[1:])
    build(L, N, g, 3, False); build(L, N, g, 3, True)
