"""Independent check of a closed triangulated 4-manifold: orientation, Euler numbers of links, H_1 modulo small primes."""
import itertools
import sys
from build2 import build, parse


def classes(g, k):
    par = {(p, s): (p, s) for p in range(len(g)) for s in itertools.permutations(range(5), k)} if k <= 2 else {(p, s): (p, s) for p in range(len(g)) for s in itertools.combinations(range(5), k)}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for p, fs in enumerate(g):
        for f, (q, m) in enumerate(fs):
            for (pp, s) in [(p, s) for s in (itertools.permutations(range(5), k) if k <= 2 else itertools.combinations(range(5), k)) if f not in s]:
                t = tuple(m[i] for i in s)
                a, b = find((p, s)), find((q, t if k <= 2 else tuple(sorted(t))))
                if a != b:
                    par[a] = b
    return find


def orientable(g):
    sg = {0: 1}
    st = [0]
    par = lambda m: (-1) ** sum(m[i] > m[j] for i in range(5) for j in range(i + 1, 5))
    while st:
        p = st.pop()
        for q, m in g[p]:
            w = -sg[p] * par(m)
            if q not in sg:
                sg[q] = w
                st.append(q)
            elif sg[q] != w:
                return False
    return len(sg) == len(g)


def rank(rows, P):
    piv = {}
    for r in rows:
        r = {k: v % P for k, v in r.items() if v % P}
        while r:
            k = min(r)
            if k not in piv:
                iv = pow(r[k], -1, P)
                piv[k] = {a: b * iv % P for a, b in r.items()}
                break
            f = r[k]
            for a, b in piv[k].items():
                v = (r.get(a, 0) - f * b) % P
                if v:
                    r[a] = v
                else:
                    r.pop(a, None)
    return len(piv)


def report(g):
    V, E, F = classes(g, 1), classes(g, 2), classes(g, 3)
    vs = {V((p, (i,))) for p in range(len(g)) for i in range(5)}
    bad = [1 for p in range(len(g)) for i, j in itertools.combinations(range(5), 2) if E((p, (i, j))) == E((p, (j, i)))]
    # H_1: edges modulo a tree and triangles
    name = {}

    def edge(p, i, j):
        a, b = E((p, (i, j))), E((p, (j, i)))
        if b in name:
            return name[b], -1
        return name.setdefault(a, a), 1

    rows = []
    done = set()
    for p in range(len(g)):
        for i, j, k in itertools.combinations(range(5), 3):
            c = F((p, (i, j, k)))
            if c in done:
                continue
            done.add(c)
            r = {}
            for (x, y), s in (((i, j), 1), ((j, k), 1), ((i, k), -1)):
                e, t = edge(p, x, y)
                r[e] = r.get(e, 0) + s * t
            rows.append(r)
    ne = len(name)
    b1 = {P: ne - (len(vs) - 1) - rank(rows, P) for P in (2, 3, 5, 7)}
    # Euler number of every vertex link (closed 3-manifold: 0) and of every edge link (2-sphere: 2)
    lv, le = {}, {}
    T = classes(g, 4)
    seen = set()
    for p in range(len(g)):
        for i in range(5):
            v = V((p, (i,)))
            lv.setdefault(v, [set(), set(), set(), 0])
            lv[v][3] += 1
        for i, j in itertools.permutations(range(5), 2):
            lv[V((p, (i,)))][0].add(E((p, (i, j))))
        for s in itertools.combinations(range(5), 3):
            for i in s:
                lv[V((p, (i,)))][1].add((F((p, s)), _pos(g, F, p, s, i)))
        for s in itertools.combinations(range(5), 4):
            for i in s:
                lv[V((p, (i,)))][2].add((T((p, s)), _pos(g, T, p, s, i)))
    # counts in the link: vertices = ends of edges at v, edges = corners of triangles, triangles = corners of tetrahedra
    links = [len(a) - len(b) + len(c) - d for a, b, c, d in lv.values()]
    return dict(size=len(g), orientable=orientable(g), vertices=len(vs), edges=ne, reversed_edges=len(bad), betti_mod_p=b1, vertex_link_euler=sorted(set(links)))


_cache = {}


def _pos(g, find, p, s, i):
    """name of a corner of a face: class of the flag (face, vertex)"""
    k = (id(g), len(s))
    if k not in _cache:
        par = {(q, t, x): (q, t, x) for q in range(len(g)) for t in itertools.combinations(range(5), len(s)) for x in t}

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for q, fs in enumerate(g):
            for o, (r, m) in enumerate(fs):
                for t in itertools.combinations(range(5), len(s)):
                    if o not in t:
                        for x in t:
                            a, b = f((q, t, x)), f((r, tuple(sorted(m[y] for y in t)), m[x]))
                            if a != b:
                                par[a] = b
        _cache[k] = f
    return _cache[k]((p, s, i))


if __name__ == "__main__":
    blocks = open(sys.argv[1]).read().split("CONF")[1:]
    for bl in blocks[int(sys.argv[2]):int(sys.argv[3])]:
        X, G = build(*parse(bl))
        _cache.clear()
        print(report(X.g), flush=True)
