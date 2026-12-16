# The class D2: points and cycles, closed under joins, gluing along complete subgraphs, and attaching pages to a flat core as in
# groups-with-a-flat-core-and-pages-are-hs-stable. A variant of racg_small_graphs.py. Stable means: in D2 and without a bad join.
"""Which graphs on at most 6 vertices are settled by right-angled-coxeter-flexible-stability-dichotomy?

D = smallest class of finite graphs that contains the point and all cycles C_n (n >= 4) and is
closed under gluing two graphs along a complete subgraph (possibly empty) and under joins.
A graph has a "bad join" if it contains an induced join of two 3-vertex graphs with at most
one edge each. Prints, for each number of vertices, the number of isomorphism classes, of those
in D with and without a bad join, and of those outside D without a bad join (undecided).
Exhaustive over labelled graphs, pure Python. The first decomposition found is enough, because D is
closed under induced subgraphs (see section 5 of the proof node).
"""
from itertools import combinations, permutations
from functools import lru_cache


def run(n):
    pairs = list(combinations(range(n), 2))
    idx = {p: k for k, p in enumerate(pairs)}
    perms = [[idx[tuple(sorted((p[a], p[b])))] for a, b in pairs] for p in permutations(range(n))]
    seen, reps = bytearray(1 << len(pairs)), []
    for m in range(1 << len(pairs)):
        if not seen[m]:
            reps.append(m)
            bits = [k for k in range(len(pairs)) if m >> k & 1]
            for q in perms:
                x = 0
                for k in bits:
                    x |= 1 << q[k]
                seen[x] = 1
    res = [0, 0, 0, 0]
    und = []
    for m in reps:
        adj = [0] * n
        for k, (a, b) in enumerate(pairs):
            if m >> k & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        inD, bad = member(adj, (1 << n) - 1), badjoin(adj, n)
        if inD:
            res[1 if not bad else 2] += 1
        elif not bad:
            res[3] += 1
            und.append([p for k, p in enumerate(pairs) if m >> k & 1])
        res[0] += 1
    return res, und


def bits(s):
    return [i for i in range(s.bit_length()) if s >> i & 1]


def comps(adj, s, comp=False):
    out = []
    while s:
        c = f = s & -s
        while f:
            g = 0
            for i in bits(f):
                g |= (~adj[i] if comp else adj[i]) & s & ~c & ~(1 << i)
            c |= g
            f = g
        out.append(c)
        s &= ~c
    return out


def clique(adj, s):
    return all((adj[i] | 1 << i) & s == s for i in bits(s))


def member(adj, full):
    @lru_cache(None)
    def f(s):
        if s & (s - 1) == 0:
            return True
        cc = comps(adj, s, True)
        if len(cc) > 1:
            return all(f(c) for c in cc)
        t = s
        while t:
            t = (t - 1) & s
            if clique(adj, t):
                cs = comps(adj, s & ~t)
                if len(cs) > 1:
                    return all(f(c | t) for c in cs)
        cs = comps(adj, s)
        if len(cs) == 1 and all(bin(adj[i] & s).count("1") == 2 for i in bits(s)):
            return True
        # flat core: an induced subgraph L0 that is a join of single vertices and of pairs of non-adjacent vertices; every component c of the rest
        # is either the inner part of a path of length >= 3 between the two vertices of a pair, joined completely to a set J' of other vertices of L0,
        # or is joined completely to its neighbourhood J in L0; the pairs met by J' come before the pair of the path in some order;
        # and no pair of L0 has one vertex used alone by one component and the other vertex used alone by another one.
        t = s
        while t:
            t = (t - 1) & s
            if t & (t - 1) and all(bin(t & ~adj[i] & ~(1 << i)).count("1") <= 1 for i in bits(t)) and page_split(adj, s, t, f):
                return True
        return False
    return f(full)


def path_pair(adj, c, nb, core):
    """The pair (a, b) such that c is the inner part of a path of length >= 3 from a to b, all of c joined to the rest of nb; or None."""
    if bin(c).count("1") < 2:
        return None
    for a in bits(nb):
        for b in bits(nb):
            if a < b and not adj[a] >> b & 1:
                ab = 1 << a | 1 << b
                if all(adj[i] & nb & ~ab == nb & ~ab and bin(adj[i] & (c | ab)).count("1") == 2 for i in bits(c)) \
                        and all(bin(adj[i] & c).count("1") == 1 for i in (a, b)):
                    return a, b
    return None


def page_split(adj, s, core, f):
    alone = 0
    before = set()  # (pair used in J', pair of the path), pairs named by their bit sets
    partner = {i: core & ~adj[i] & ~(1 << i) for i in bits(core)}
    for c in comps(adj, s & ~core):
        nb = 0
        for i in bits(c):
            nb |= adj[i] & core
        for i in bits(nb):
            if partner[i] & ~nb:
                alone |= 1 << i
        ab = path_pair(adj, c, nb, core)
        if ab:
            pair = 1 << ab[0] | 1 << ab[1]
            for i in bits(nb & ~pair):
                if partner[i]:
                    before.add((partner[i] | 1 << i, pair))
        elif not all(adj[i] & nb == nb for i in bits(c)) or not f(c):
            return False
    if any(alone & partner[i] for i in bits(alone)):
        return False
    while before:  # the relation must have no cycle
        free = {x for x, y in before} - {y for x, y in before}
        if not free:
            return False
        before = {(x, y) for x, y in before if x not in free}
    return True


def badjoin(adj, n):
    tri = [sum(1 << i for i in c) for c in combinations(range(n), 3)
           if sum(adj[a] >> b & 1 for a, b in combinations(c, 2)) <= 1]
    return any(not a & b and all(adj[i] & b == b for i in bits(a)) for a, b in combinations(tri, 2))


for n in range(1, 7):
    r, und = run(n)
    print(n, "classes", r[0], "in D2 stable", r[1], "in D2 unstable", r[2], "undecided", r[3])
    for e in und:
        print("   undecided:", e)
