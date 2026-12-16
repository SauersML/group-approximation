#!/usr/bin/env python3
"""Exact experiment (standard library): P in R^m invariant under all coordinate
permutations and under -1.  For N = {} , {k} , {k<j} count the faces of P whose
centroid is constant on the blocks 1..k, k+1..j, j+1..m with strictly falling
values.  They are the faces of the section with the block-constant vectors, which
is also the projection.  Compare the sum with 3^m, and look at the pairs without
such a face.   usage: perm_check.py seed seconds [m ...]
"""
import itertools, math, random, sys, time
from fractions import Fraction


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def hull2(pts):
    pts = sorted(set(pts))
    if len(pts) < 3:
        return pts

    def half(ps):
        h = []
        for p in ps:
            while len(h) > 1 and ((h[-1][0] - h[-2][0]) * (p[1] - h[-2][1])
                                  - (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0])) <= 0:
                h.pop()
            h.append(p)
        return h[:-1]
    return half(pts) + half(pts[::-1])


def polygon(pts, n):
    """corners of the coplanar points in order, counterclockwise seen from n"""
    i = max(range(3), key=lambda t: abs(n[t]))
    a, b = [(1, 2), (2, 0), (0, 1)][i]
    back = {(p[a], p[b]): p for p in pts}
    h = [back[q] for q in hull2(list(back))]
    return h if n[i] > 0 else h[::-1]


def wrap(p, q, pts):
    """normal n of the hull plane through p,q with n.(s-p) <= 0 for all s"""
    d = sub(q, p)
    n = None
    for s in pts:
        c = cross(d, sub(s, p))
        if c == (0, 0, 0):
            continue
        if n is None or dot(n, sub(s, p)) > 0:
            n = c
    return n


def hull3(pts):
    """list of facets (corner lists); pts = distinct integer triples, 3-dim"""
    p = max(pts)
    # supporting plane parallel to the z-axis through p and a second point
    best = None
    for s in pts:
        d = (s[0] - p[0], s[1] - p[1])
        if d == (0, 0):
            continue
        if best is None or best[0] * d[1] - best[1] * d[0] > 0:
            best = d
    n = (best[1], -best[0], 0)
    if any(dot(n, sub(s, p)) > 0 for s in pts):
        n = (-n[0], -n[1], 0)
    on = [s for s in pts if dot(n, sub(s, p)) == 0]
    far = max(on)
    base = min(on)
    line = all(cross(sub(far, base), sub(s, base)) == (0, 0, 0) for s in on)
    if line:
        n = wrap(base, far, pts)
    todo = [n]
    facets = {}
    edges = set()
    first = base if line else p
    todo = [(n, first)]
    while todo:
        n, q = todo.pop()
        on = [s for s in pts if dot(n, sub(s, q)) == 0]
        key = frozenset(on)
        if key in facets:
            continue
        assert all(dot(n, sub(s, q)) <= 0 for s in pts)
        c = polygon(on, n)
        facets[key] = c
        for a, b in zip(c, c[1:] + c[:1]):
            if (b, a) not in edges:
                m = wrap(b, a, pts)
                todo.append((m, a))
            edges.add((a, b))
    fs = list(facets.values())
    V = {v for c in fs for v in c}
    E = {frozenset((a, b)) for c in fs for a, b in zip(c, c[1:] + c[:1])}
    assert len(V) - len(E) + len(fs) == 2, (len(V), len(E), len(fs))
    return V, E, fs


def full(face, r):
    if any(v[i] < v[i + 1] for v in face for i in range(r - 1)):
        return False
    s = [sum(v[i] for v in face) for i in range(r)]
    return all(s[i] > s[i + 1] for i in range(r - 1))


def block_points(gens, sizes, scale):
    """all block averages (times scale) of all permutations of +-gens"""
    out = set()
    for g in gens:
        vals = sorted(set(g))
        mult = [g.count(v) for v in vals]

        def rec(i, left, acc):
            if i == len(vals):
                if not any(left):
                    out.add(tuple(acc))
                    out.add(tuple(-t for t in acc))
                return
            r = len(left)

            def put(b, rest, l, a):
                if b == r:
                    if rest == 0:
                        rec(i + 1, l, a)
                    return
                for c in range(min(rest, l[b]) + 1):
                    put(b + 1, rest - c, l[:b] + [l[b] - c] + l[b + 1:],
                        a[:b] + [a[b] + c * vals[i] * scale // sizes[b]]
                        + a[b + 1:])
            put(0, mult[i], left, acc)
        rec(0, list(sizes), [0] * len(sizes))
    return out


def study(m, gens):
    """gens = integer tuples; returns None if P is not full-dimensional"""
    if all(sum(g) == 0 for g in gens) or all(len(set(g)) == 1 for g in gens):
        return None
    scale = math.lcm(*range(1, m + 1))
    n1 = {}
    prof = {}
    for k in range(1, m):
        h = hull2(list(block_points(gens, (k, m - k), scale)))
        cells = [[v] for v in h] + [[a, b] for a, b in zip(h, h[1:] + h[:1])]
        n1[k] = sum(full(c, 2) for c in cells)
        # profile f_k(s) at the corners: s = mean, f = u1-u2
        prof[k] = sorted((k * v[0] + (m - k) * v[1], v[0] - v[1])
                         for v in h if v[0] >= v[1])
    n2 = {}
    for k in range(1, m):
        for j in range(k + 1, m):
            V, E, F = hull3(list(block_points(gens, (k, j - k, m - j), scale)))
            n2[k, j] = (sum(full([v], 3) for v in V)
                        + sum(full(list(e), 3) for e in E)
                        + sum(full(f, 3) for f in F))
    tot = 3
    for k in n1:
        tot += math.comb(m, k) * n1[k]
    for (k, j), c in n2.items():
        tot += c * math.factorial(m) // (math.factorial(k)
               * math.factorial(j - k) * math.factorial(m - j))
    return n1, n2, tot, prof


def rand_gens(m, rng):
    gens = []
    for _ in range(rng.choice((1, 1, 2, 2, 3))):
        t = rng.random()
        if t < 0.7:
            k = rng.randrange(0, m)
            a, b = rng.randrange(-4, 5), rng.randrange(-4, 5)
            gens.append((a,) * k + (b,) * (m - k))
            if rng.random() < 0.3:          # prism: add the shifted mirror image
                h = rng.randrange(1, 5)
                g = gens[-1]
                s = sum(g)
                g = tuple(m * x - s for x in g)
                gens[-1] = tuple(x + h * m for x in g)
                gens.append(tuple(-x + h * m for x in g))
        else:
            gens.append(tuple(rng.randrange(-3, 4) for _ in range(m)))
    return gens


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 12
    ms = [int(t) for t in sys.argv[3:]] or [3, 4, 5]
    cube = {m: study(m, [tuple([1] * k + [-1] * (m - k)) for k in range(m + 1)])
            for m in ms}
    crs = {m: study(m, [tuple([1] + [0] * (m - 1))]) for m in ms}
    for m in ms:
        print("m", m, "3^m", 3 ** m, "cube", cube[m][2], "cross-polytope",
              crs[m][2])
    rng = random.Random(seed)
    t0 = time.process_time()
    num = 0
    low = {m: None for m in ms}
    bad_total = []
    bad_local = []
    fails = 0
    equal = {}
    while time.process_time() - t0 < budget:
        m = rng.choice(ms)
        g = rand_gens(m, rng)
        r = study(m, g)
        if r is None:
            continue
        n1, n2, tot, prof = r
        num += 1
        if low[m] is None or tot < low[m][0]:
            low[m] = (tot, g)
        if tot == 3 ** m:
            equal[m] = equal.get(m, 0) + 1
        if tot < 3 ** m:
            bad_total.append((m, g, n1, n2, tot))
        fails += sum(1 for c in n2.values() if c == 0)
        for k in range(1, m):
            for l in range(1, m):
                if 2 * (k + l) <= m:
                    need = 1 + (n2[k, k + l] == 0) + (n2[l, k + l] == 0)
                    if n2[k, m - l] < need:
                        bad_local.append((m, g, k, l, n1, n2, tot))
    print("polytopes", num, "pairs without a face", fails)
    print("smallest sums", low, "equal to 3^m", equal)
    print("sum below 3^m:", len(bad_total), bad_total[:3])
    print("local rule broken:", len(bad_local), bad_local[:3])


main()
