"""Finite part of op-hadwiger-zero-one-unconditional-proof.

A complex D on [d] is given by its facets (bit masks).  An order pi is a tuple listing [d] from lowest to highest.
A facet F is GOOD for pi if for every j not in F the set {i in F : i below j} + {j} is a face of D.
A scheme is a map s -> pi^s, s in {0,1}^d, such that for every facet F and every sign pattern on F some s extending
the pattern has F good for pi^s.  For every complex on d <= 5 vertices (all vertices used, not a full simplex), up to
permutation of the vertices, the program finds a scheme by a randomised search and then checks it from the definition
in `verify`, which shares no code or data with the search.  Only `verify` matters for correctness.
Run: python3 zero_one_unconditional_dim5.py      (under a minute)
"""
import itertools, random

def need(ok, what):
    if not ok: raise SystemExit("FAILED: " + str(what))

def antichains(d):
    """all antichains of nonempty proper subsets of [d], exactly one per orbit, in canonical form"""
    maps = [[sum(1 << p[i] for i in range(d) if x >> i & 1) for x in range(1 << d)] for p in itertools.permutations(range(d))]
    canon = lambda A: min(tuple(sorted(m[x] for x in A)) for m in maps)
    out, cur = [], {()}
    while cur:
        nxt = set()
        for A in cur:
            for x in range(1, (1 << d) - 1):
                if all(x & y != x and x & y != y for y in A): nxt.add(canon(A + (x,)))
        out += sorted(nxt); cur = nxt
    return out

def search(d, fac, rnd, maxit=3000):
    N = 1 << d; n = len(fac); face = [any(x & f == x for f in fac) for x in range(N)]; order_of = {}
    for o in itertools.permutations(range(d)):
        g = 0
        for a, f in enumerate(fac):
            b = 0
            for v in o:
                if f >> v & 1: b |= 1 << v
                elif not face[b | 1 << v]: break
            else: g |= 1 << a
        order_of[g] = o
    G = [g for g in order_of if not any(g != h and g & h == g for h in order_of)]
    cur = [rnd.choice(G) for _ in range(N)]; cnt = {(a, s & f): 0 for a, f in enumerate(fac) for s in range(N)}
    def add(s, g, q):
        for a in range(n):
            if g >> a & 1: cnt[a, s & fac[a]] += q
    for s in range(N): add(s, cur[s], 1)
    for _ in range(maxit):
        bad = [k for k, v in cnt.items() if v == 0]
        if not bad: return [order_of[g] for g in cur]
        a, r = rnd.choice(bad); best = None
        for s in range(N):
            if s & fac[a] != r: continue
            g0 = cur[s]; add(s, g0, -1); z = [cnt[b, s & fac[b]] == 0 for b in range(n)]; add(s, g0, 1)
            for g in G:
                if g >> a & 1:
                    c = sum((not g >> b & 1) - (not g0 >> b & 1) for b in range(n) if z[b]) + 1.2 * rnd.random()
                    if best is None or c < best[0]: best = (c, s, g)
        if best is None: return None
        _, s, g = best; add(s, cur[s], -1); cur[s] = g; add(s, g, 1)
    return None

def verify(d, masks, scheme):
    facets = [frozenset(i for i in range(d) if f >> i & 1) for f in masks]
    is_face = lambda X: any(X <= H for H in facets)
    need(len(scheme) == 2 ** d and all(sorted(o) == list(range(d)) for o in scheme), "scheme format")
    for F in facets:
        els = sorted(F)
        for pattern in itertools.product((0, 1), repeat=len(els)):
            hit = False
            for s in range(2 ** d):
                if any((s >> i & 1) != b for i, b in zip(els, pattern)): continue
                o = scheme[s]
                if all(is_face({i for i in F if o.index(i) < o.index(j)} | {j}) for j in range(d) if j not in F): hit = True; break
            if not hit: return False
    return True

if __name__ == "__main__":
    rnd = random.Random(1)
    # numbers of antichains up to symmetry: 5, 10, 30, 210 in all, minus {}, {empty set}, {[d]}
    for d, classes in ((2, 2), (3, 7), (4, 27), (5, 207)):
        L = antichains(d); need(len(L) == classes, ("number of classes", d, len(L))); used = 0
        for A in L:
            u = 0
            for f in A: u |= f
            if u != (1 << d) - 1: continue
            for attempt in range(20):
                S = search(d, A, rnd)
                if S: break
            need(S and verify(d, A, S), ("no scheme", d, A)); used += 1
        print("d =", d, ":", used, "complexes, each has a verified scheme with", 2 ** d, "members")
