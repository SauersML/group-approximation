#!/usr/bin/env python3
"""Exact number of faces of a polytope P with a large mirror group (standard
library only), for W = S_m1 x ... x S_mq acting on V = sum of {x in R^mi: sum 0}
plus f free directions, and P = -P.

A generator is (g, h): g = tuple of coordinates g_a >= 0 in the basis omega_a
(all nodes a of all components), h = tuple of f integers.  P is the hull of the
W-orbits of the generators and of their images under -w0.  For y in the closed
chamber the maximum of y on an orbit is attained at the generator itself, so on
the chamber the support function is a maximum of few linear functions.  Faces of
P up to W = pairs (J_act, I): I = generators where y is maximal, J_act = the part
of {a: y_a = 0} that moves them.  All cells are found from the extreme rays of
{(y,t): y_a >= 0, t >= <y,g_i>} by the double description method in integers.
"""
import math, random, sys, time
from fractions import Fraction


class Group:
    def __init__(self, ms, f):
        self.ms, self.f = ms, f
        self.nodes = [(i, k) for i, m in enumerate(ms) for k in range(1, m)]
        self.n = len(self.nodes)
        self.idx = {v: t for t, v in enumerate(self.nodes)}
        self.sig = [self.idx[i, ms[i] - k] for i, k in self.nodes]
        self.G = [[0] * self.n for _ in self.nodes]
        for a, (i, k) in enumerate(self.nodes):
            for b, (j, l) in enumerate(self.nodes):
                if i == j:              # m * <omega_k, omega_l>
                    self.G[a][b] = min(k, l) * (ms[i] - max(k, l))
        self.nb = [0] * self.n
        for a, (i, k) in enumerate(self.nodes):
            for l in (k - 1, k + 1):
                if (i, l) in self.idx:
                    self.nb[a] |= 1 << self.idx[i, l]
        self.dim = self.n + f
        self.cache = {}

    def orbit(self, N):
        """|W| / |W without the nodes in the bit set N|"""
        if N not in self.cache:
            r = 1
            for i, m in enumerate(self.ms):
                cut = [0] + [k for k in range(1, m)
                             if N >> self.idx[i, k] & 1] + [m]
                r *= math.factorial(m)
                for a, b in zip(cut, cut[1:]):
                    r //= math.factorial(b - a)
            self.cache[N] = r
        return self.cache[N]


def rays_of(cons, dim):
    """extreme rays (vector, tight mask) of {v: c.v >= 0 for c in cons}"""
    # independent start set
    base, rows = [], []
    for i, c in enumerate(cons):
        r = [Fraction(x) for x in c]
        for p, q in rows:
            if r[p]:
                f = r[p]
                r = [x - f * y for x, y in zip(r, q)]
        p = next((j for j in range(dim) if r[j]), None)
        if p is None:
            continue
        r = [x / r[p] for x in r]
        rows = [(a, [x - b[p] * y for x, y in zip(b, r)]) for a, b in rows]
        rows.append((p, r))
        base.append(i)
        if len(base) == dim:
            break
    if len(base) < dim:
        return None
    M = [[Fraction(x) for x in cons[i]] + [Fraction(int(i == j)) for j in base]
         for i in base]
    for c in range(dim):
        q = next(r for r in range(c, dim) if M[r][c])
        M[c], M[q] = M[q], M[c]
        d = M[c][c]
        M[c] = [x / d for x in M[c]]
        for r in range(dim):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    full = sum(1 << i for i in base)
    rays = []
    for t, i in enumerate(base):
        v = [M[r][dim + t] for r in range(dim)]
        l = math.lcm(*(x.denominator for x in v))
        v = [int(x * l) for x in v]
        g = math.gcd(*v)
        rays.append(([x // g for x in v], full & ~(1 << i)))
    for i, c in enumerate(cons):
        if i in base:
            continue
        val = [sum(x * y for x, y in zip(c, v)) for v, _ in rays]
        new = [(v, m | (1 << i) if s == 0 else m)
               for (v, m), s in zip(rays, val) if s >= 0]
        P = [t for t, s in enumerate(val) if s > 0]
        Q = [t for t, s in enumerate(val) if s < 0]
        for p in P:
            for q in Q:
                m = rays[p][1] & rays[q][1]
                if bin(m).count("1") < dim - 2:
                    continue
                if any(m & r[1] == m for t, r in enumerate(rays)
                       if t != p and t != q):
                    continue
                v = [val[p] * y - val[q] * x
                     for x, y in zip(rays[p][0], rays[q][0])]
                g = math.gcd(*v)
                new.append(([x // g for x in v], m | (1 << i)))
        rays = new
        if not rays:
            return None
    return rays


def close(W, gens):
    out = []
    for g, h in gens:
        for v in ((tuple(g), tuple(h)),
                  (tuple(g[W.sig[a]] for a in range(W.n)),
                   tuple(-x for x in h))):
            if v not in out:
                out.append(v)
    return out


def count(W, gens, sym=True):
    """(total number of faces, {N: number of orbits of faces}) or None"""
    gs = close(W, gens) if sym else [(tuple(g), tuple(h)) for g, h in gens]
    n, f = W.n, W.f
    cons = [[int(a == b) for b in range(n + f + 1)] for a in range(n)]
    lin = []
    for g, h in gs:
        l = [sum(W.G[a][b] * g[b] for b in range(n)) for a in range(n)] + list(h)
        lin.append(l)
        cons.append([-x for x in l] + [1])
    # P must be full-dimensional: the constraints must cut out a pointed cone
    for i, m in enumerate(W.ms):
        if not any(g[a] for g, _ in gs for a in range(n) if W.nodes[a][0] == i):
            return None
    R = rays_of(cons, n + f + 1)
    if R is None or any(v[-1] <= 0 for v, _ in R):
        return None
    masks = {m for _, m in R}
    seen = set(masks)
    todo = list(masks)
    while todo:
        a = todo.pop()
        for b in masks:
            c = a & b
            if c not in seen:
                seen.add(c)
                todo.append(c)
    low = (1 << n) - 1
    faces = {}
    for c in seen:
        I = c >> n
        if not I:
            continue
        J = c & low
        moved = 0                       # nodes a with g_a > 0 for some i in I
        for i, (g, _) in enumerate(gs):
            if I >> i & 1:
                for a in range(n):
                    if g[a]:
                        moved |= 1 << a
        act = J & moved
        while True:
            more = act
            for a in range(n):
                if act >> a & 1:
                    more |= W.nb[a] & J
            if more == act:
                break
            act = more
        near = 0
        for a in range(n):
            if act >> a & 1:
                near |= W.nb[a]
        inact = low & ~act & ~moved & ~near
        faces[act, I] = low & ~(act | inact)
    tot = 1
    by = {0: 1}
    for N in faces.values():
        tot += W.orbit(N)
        by[N] = by.get(N, 0) + 1
    return tot, by


def unit(W, i, k, u=1):
    g = [0] * W.n
    if k:
        g[W.idx[i, k]] = u
    return g


def selftest():
    for m in range(2, 7):               # cube and cross-polytope in R^m
        W = Group((m,), 1)
        # e_A - e_(rest), |A| = k: omega part 2 omega_k, mean (2k-m)/m, times m
        cube = [(unit(W, 0, k if k < m else 0, 2), (2 * k - m,))
                for k in range(m + 1)]
        cross = [(unit(W, 0, 1), (1,))]
        a, b = count(W, cube), count(W, cross)
        print("m", m, "cube", a[0], "cross", b[0], "3^m", 3 ** m)
        assert a[0] == b[0] == 3 ** m
    for m in range(3, 9):               # projection of the cross-polytope
        W = Group((m,), 0)
        print("m", m, "slice", count(W, [(unit(W, 0, 1), ())])[0])
    W = Group((4, 4), 1)
    # twisted prism over (tetrahedron x tetrahedron): 2*225 + 51^2 = 3051
    g = [x + y for x, y in zip(unit(W, 0, 1), unit(W, 1, 1))]
    print("twisted prism", count(W, [(g, (1,))])[0], "expected", 450 + 51 ** 2)


def rnd(W, rng):
    gens = []
    for _ in range(rng.choice((1, 2, 2, 3, 3, 4))):
        g = [0] * W.n
        for i, m in enumerate(W.ms):
            t = rng.random()
            if t < 0.3:
                continue
            for _ in range(1 if t < 0.9 else 2):
                g[W.idx[i, rng.randrange(1, m)]] = rng.choice((1, 1, 1, 2, 3, 4, 6))
        h = tuple(rng.choice((0, 0, 1, 1, 2, 3, -1, -2, 4, 6)) for _ in range(W.f))
        gens.append((g, h))
    return gens


def mutate(W, gens, rng):
    gens = [(list(g), list(h)) for g, h in gens]
    t = rng.random()
    if t < 0.15 and len(gens) < 5:
        gens += rnd(W, rng)[:1]
    elif t < 0.3 and len(gens) > 1:
        gens.pop(rng.randrange(len(gens)))
    else:
        g, h = rng.choice(gens)
        k = rng.randrange(W.n + W.f)
        if k < W.n:
            g[k] = max(0, g[k] + rng.choice((-2, -1, 1, 2, -g[k])))
        else:
            h[k - W.n] += rng.choice((-2, -1, 1, 2, -h[k - W.n]))
    return [(tuple(g), tuple(h)) for g, h in gens]


def main():
    if len(sys.argv) < 2:
        selftest()
        return
    ms = tuple(int(x) for x in sys.argv[1].split(","))
    f, seed, budget = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    W = Group(ms, f)
    goal = 3 ** W.dim
    rng = random.Random(seed)
    t0 = time.process_time()
    num, low, ties, near = 0, None, {}, {}
    while time.process_time() - t0 < budget:
        cur = rnd(W, rng)
        r = count(W, cur)
        if r is None:
            continue
        val = r[0]
        for _ in range(40):
            if time.process_time() - t0 > budget:
                break
            nxt = mutate(W, cur, rng)
            r2 = count(W, nxt)
            if r2 is None:
                continue
            num += 1
            near[r2[0]] = near.get(r2[0], 0) + 1
            if low is None or r2[0] < low[0]:
                low = (r2[0], nxt, r2[1])
            if r2[0] == goal and len(ties) < 6:
                ties[str(sorted(nxt))] = 1
            if r2[0] <= val or rng.random() < 0.05:
                cur, val = nxt, r2[0]
    print("W", ms, "free", f, "dim", W.dim, "3^d", goal, "polytopes", num)
    print("smallest", low[0], low[1])
    print("values", sorted(near.items())[:8])
    for t in ties:
        print("  equal:", t)
    if low[0] < goal:
        print("BELOW 3^d", low)


if __name__ == "__main__":
    main()
