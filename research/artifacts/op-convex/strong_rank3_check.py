"""Test of Lemma 4 of op-hadwiger-matroid-bodies-proof (rank 3, six elements).

For a rank 3 matroid on {0,...,5} with two disjoint bases the orders are built
as in the text, for every pair of disjoint bases and every exchange pair, and
the definition of a strong order map is tested for every independent set E
and all prescribed values.  Matroids: the six simple ones without a four-point
line, and random ones given by vectors over small fields (with parallel
elements and longer lines).
Control: the rules in (b) fixed the wrong way (both bad parities equal).
"""
import random
from itertools import combinations

X = range(6)
LINES = {
    "U36": [], "P6": [(0, 1, 2)], "R6": [(0, 1, 2), (3, 4, 5)],
    "Q6": [(0, 1, 2), (0, 3, 4)], "W3": [(0, 1, 2), (2, 3, 4), (4, 5, 0)],
    "K4": [(0, 1, 2), (2, 3, 4), (4, 5, 0), (1, 3, 5)],
}


def rank_from_bases(bases):
    tab = {}
    for k in range(7):
        for c in combinations(X, k):
            s = frozenset(c)
            tab[s] = max(len(s & b) for b in bases)
    return tab


def bases_from_vectors(vs, p):
    out = []
    for a, b, c in combinations(X, 3):
        (x, y, z), (u, v, w), (r, s, t) = vs[a], vs[b], vs[c]
        if (x * (v * t - w * s) - y * (u * t - w * r)
                + z * (u * s - v * r)) % p:
            out.append(frozenset((a, b, c)))
    return out


def divisions(z):
    a, b, c, d = z
    return [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]


def build(bases, e, f, wrong):
    """the orders, highest element first; None if no control is possible"""
    z = [v for v in X if v not in (e, f)]
    bs = set(bases)
    par = {t: [set(q) for q in combinations(z, 2)
               if frozenset(q) | {t} not in bs] for t in (e, f)}

    def fit(n):
        return [d for d in divisions(z) if all(any(set(p) == q for p in d)
                                               for q in n)]
    both = fit(par[e] + par[f])
    if both:
        if wrong:
            return None
        div = {e: both[0], f: both[0]}
    else:
        div = {e: fit(par[e])[0], f: fit(par[f])[0]}
    flip = {e: 0, f: 0}

    def chosen(t, s):
        (a, a1), (b, b1) = div[t]
        return ((a, a1)[(s >> a ^ s >> a1) & 1],
                (b, b1)[(s >> b ^ s >> b1 ^ flip[t]) & 1])
    if not both:
        def bad(t, o, s):
            """parity class test: is the chosen pair a pair of P_o?"""
            return set(chosen(t, s)) in [set(p) for p in div[o]]
        same = bad(e, f, 0) == bad(f, e, 0)
        if same != wrong:
            flip[f] = 1
    orders = []
    for s in range(64):
        t = f if (s >> e ^ s >> f) & 1 else e
        (a, a1), (b, b1) = div[t]
        c, d = chosen(t, s)
        if (s >> e ^ s >> a ^ s >> b) & 1:
            top = [c, d, t]
        elif (s >> a1 ^ s >> b1) & 1:
            top = [t, c, d]
        else:
            top = [t, d, c]
        orders.append(top + [v for v in X if v not in top])
    return orders


def strong(orders, rk):
    for k in range(1, 4):
        for c in combinations(X, k):
            e = frozenset(c)
            if rk[e] != k:
                continue
            ok = set()
            for s, o in enumerate(orders):
                up, good = set(), True
                for j in o:
                    if j in e:
                        a = frozenset(up | (e - {j}))
                        if rk[a | {j}] != rk[a]:
                            good = False
                            break
                    up.add(j)
                if good:
                    ok.add(tuple(s >> v & 1 for v in X if v not in e))
            if len(ok) != 2 ** (6 - k):
                return False
    return True


def run(name, bases, stat):
    rk = rank_from_bases(bases)
    bs = set(bases)
    done = set()
    for t0 in bases:
        t1 = frozenset(X) - t0
        if t1 not in bs:
            continue
        for e in t0:
            for f in t1:
                if t0 - {e} | {f} in bs and t1 - {f} | {e} in bs \
                        and (e, f) not in done:
                    done.add((e, f))
                    for wrong in (False, True):
                        o = build(bases, e, f, wrong)
                        if o is not None:
                            r = strong(o, rk)
                            stat[wrong, r] = stat.get((wrong, r), 0) + 1
                            if not wrong and not r:
                                print("FAILURE", name, e, f)


def main():
    stat = {}
    for name, ls in LINES.items():
        bad = {frozenset(x) for x in ls}
        run(name, [frozenset(c) for c in combinations(X, 3)
                   if frozenset(c) not in bad], stat)
    print("six simple ones:", stat, flush=True)
    rng = random.Random(3)
    stat, seen = {}, set()
    while len(seen) < 60:
        p = rng.choice([2, 2, 3, 3, 5, 7])
        vs = [tuple(rng.randrange(p) for _ in range(3)) for _ in X]
        b = bases_from_vectors(vs, p)
        key = frozenset(b)
        if key in seen or not any(frozenset(X) - x in key for x in b):
            continue
        seen.add(key)
        run("vectors", b, stat)
    print("60 matroids from vectors:", stat)
    print("(keys: control?, strong?)")


if __name__ == "__main__":
    main()
