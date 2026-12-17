"""Triangulate X: two copies of P x P (P = pair of pants), glued along six seams S^1 x P, caps folded away.

Fibrewise triangulations of S^1 x surface with one vertex per fibre circle are given by odd integers m2(e)
(twice a half integer m) on oriented edges with sum +-1 around every triangle:
sum -1: the corners are raised in the cyclic order (0,1,2); sum +1: in the order (0,2,1).
A tetrahedron over a triangle is named by the corner it raises; its facet record is (pent, (lo, hi, next, nextnext)).
"""
import itertools
import random
from collections import deque


# ---------- free group words (tuples of nonzero ints) ----------
def mul(*ws):
    o = []
    for w in ws:
        for x in w:
            if o and o[-1] == -x:
                o.pop()
            else:
                o.append(x)
    return tuple(o)


def inv(w):
    return tuple(-x for x in reversed(w))


def power(w, n):
    return mul(*([w if n > 0 else inv(w)] * abs(n)))


def subst(w, im):
    return mul(*[im[abs(x) - 1] if x > 0 else inv(im[abs(x) - 1]) for x in w])


# ---------- the four-dimensional complex ----------
class Complex4:
    def __init__(self):
        self.g = []

    def new(self):
        self.g.append([None] * 5)
        return len(self.g) - 1

    def join(self, a, b):
        (p, x), (q, y) = a, b
        fp, fq = 10 - sum(x), 10 - sum(y)
        assert len(set(x)) == 4 and len(set(y)) == 4
        assert self.g[p][fp] is None and self.g[q][fq] is None and (p, fp) != (q, fq), "facet used twice"
        s, t = [0] * 5, [0] * 5
        for i, j in zip(x + (fp,), y + (fq,)):
            s[i], t[j] = j, i
        self.g[p][fp], self.g[q][fq] = (q, tuple(s)), (p, tuple(t))

    def open_facets(self):
        return sum(f is None for p in self.g for f in p)

    def euler(self):
        """V - E + F - T + P by union-find on subsets of vertices of the pentachora."""
        tot = 0
        for k in range(1, 5):
            par = {}

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            sub = list(itertools.combinations(range(5), k))
            for p in range(len(self.g)):
                for s in sub:
                    par[(p, s)] = (p, s)
            for p, fs in enumerate(self.g):
                for f, gl in enumerate(fs):
                    if gl:
                        for s in sub:
                            if f not in s:
                                a, b = find((p, s)), find((gl[0], tuple(sorted(gl[1][i] for i in s))))
                                if a != b:
                                    par[a] = b
            tot += (-1) ** (k - 1) * sum(find(x) == x for x in par)
        return tot + len(self.g)


# ---------- surfaces with marking ----------
class Surf:
    """tri[t] = [corner vertices], side[t][i] = (edge, sign) for the side from corner i+1 to corner i+2 (triangles positively oriented).
    edge[e] = [v, w, label, m2, boundary?]; R[t][c] = facet record in the complex."""

    def __init__(self):
        self.tri, self.side, self.edge, self.R = {}, {}, {}, {}
        self.nt = self.ne = 0
        self.log = None

    def copy(self):
        s = Surf()
        s.tri = {t: list(v) for t, v in self.tri.items()}
        s.side = {t: list(v) for t, v in self.side.items()}
        s.edge = {e: list(v) for e, v in self.edge.items()}
        s.nt, s.ne = self.nt, self.ne
        return s

    def msum(self, t):
        return sum(sg * self.edge[e][3] for e, sg in self.side[t])

    def check(self):
        for t in self.tri:
            assert self.msum(t) in (1, -1), "bad marking"
            w = ()
            for i in (2, 0, 1):  # sides 0->1, 1->2, 2->0
                e, sg = self.side[t][i]
                a, b = self.tri[t][(i + 1) % 3], self.tri[t][(i + 2) % 3]
                v = self.edge[e]
                assert (v[0], v[1]) == ((a, b) if sg > 0 else (b, a)), "ends"
                w = mul(w, v[2] if sg > 0 else inv(v[2]))
            assert w == (), "label"

    def places(self, e):
        return [(t, i, sg) for t, s in self.side.items() for i, (f, sg) in enumerate(s) if f == e]

    # change of m on an edge by one unit along its orientation
    def can_op(self, e, d):
        return all(self.msum(t) == (-1 if sg * d > 0 else 1) for t, i, sg in self.places(e))

    def op(self, e, d, X=None):
        """returns the flip tetrahedron when e is a boundary loop: (facet, i_is_start, n) with vertices (lo_i, hi_i, lo_j, hi_j)"""
        pl = self.places(e)
        assert self.can_op(e, d)
        n = (self.edge[e][3] - 1) // 2  # along the orientation of e
        flips = []
        for t, z, sg in pl:
            a, b = (z + 1) % 3, (z + 2) % 3  # side runs a -> b
            i, j = (a, b) if self.msum(t) == -1 else (b, a)
            start = (i == a) == (sg > 0)  # corner i lies at the start of e
            if X:
                p = X.new()

                def rec(c, lo, hi, other):
                    o = {**other, z: 4}
                    return (p, (lo, hi, o[(c + 1) % 3], o[(c + 2) % 3]))

                X.join(self.R[t][i], rec(i, 0, 1, {j: 2}))
                X.join(self.R[t][j], rec(j, 2, 3, {i: 1}))
                self.R[t][j] = rec(j, 2, 3, {i: 0})
                self.R[t][i] = rec(i, 0, 1, {j: 3})
                flips.append((p, (0, 1, 2, 3)))
            flips_start = start
        self.edge[e][3] += 2 * d
        if len(pl) == 2:
            if X:
                X.join(flips[0], flips[1])
            return None
        return (flips[0] if X else None, flips_start, n)

    def cyc(self, t):
        return (0, 1, 2) if self.msum(t) == -1 else (0, 2, 1)

    def _layer(self, old, new_tris, X, order):
        """old, new_tris: list of (t, [names of its corners]); order: the four names in raising order."""
        if not X:
            return
        ps = [X.new() for _ in range(4)]
        ix = []
        for k, c in enumerate(order):
            rest = [x for x in order if x != c]
            ix.append({("lo", c): 0, ("hi", c): 1, **{x: 2 + i for i, x in enumerate(rest)}})
        for k in range(4):
            c, d = order[k], order[(k + 1) % 4]
            A, B = ix[k], ix[(k + 1) % 4]
            # after raising c: facet of k without lo_c, facet of k+1 without hi_d
            fa = tuple(A[("hi", c)] if x == c else A[x] for x in order)
            fb = tuple(B[("lo", d)] if x == d else B[x] for x in order)
            X.join((ps[k], fa), (ps[(k + 1) % 4], fb))

        def rec(names, c):
            k = order.index(names[c])
            I = ix[k]
            return (ps[k], (I[("lo", names[c])], I[("hi", names[c])], I[names[(c + 1) % 3]], I[names[(c + 2) % 3]]))

        for t, names in old:
            for c in range(3):
                X.join(self.R[t][c], rec(names, c))
            del self.R[t]
        for t, names in new_tris:
            self.R[t] = {c: rec(names, c) for c in range(3)}

    @staticmethod
    def _orders(names4, old):
        """raising orders of four corners that restrict to the given cyclic orders"""
        out = []
        a = names4[0]
        for p in itertools.permutations(names4[1:]):
            o = (a,) + p
            ok = True
            for names, c in old:
                want = [names[c[0]], names[c[1]], names[c[2]]]
                have = [x for x in o if x in want]
                r = have.index(want[0])
                if have[r:] + have[:r] != want:
                    ok = False
            if ok:
                out.append(o)
        return out

    @staticmethod
    def _sgn(names, order):
        have = [x for x in order if x in names]
        r = have.index(names[0])
        return -1 if have[r:] + have[:r] == list(names) else 1

    def flip_choices(self, e):
        pl = self.places(e)
        if len(pl) != 2 or pl[0][0] == pl[1][0]:
            return 0
        return len(self._flipdata(e)[-1])

    def _flipdata(self, e):
        (t1, i1, s1), (t2, i2, s2) = sorted(self.places(e), key=lambda x: -x[2])  # t1 sees e with sign +
        A, B, Z, Y = "A", "B", "Z", "Y"
        n1, n2 = [None] * 3, [None] * 3
        n1[i1], n1[(i1 + 1) % 3], n1[(i1 + 2) % 3] = Z, A, B
        n2[i2], n2[(i2 + 1) % 3], n2[(i2 + 2) % 3] = Y, B, A
        return t1, i1, t2, i2, n1, n2, self._orders((A, B, Z, Y), [(n1, self.cyc(t1)), (n2, self.cyc(t2))])

    def flip(self, e, choice=0, X=None):
        t1, i1, t2, i2, n1, n2, orders = self._flipdata(e)
        order = orders[choice]
        sB, sA = self.side[t1][(i1 + 1) % 3], self.side[t1][(i1 + 2) % 3]  # sides B->Z, Z->A
        rA, rB = self.side[t2][(i2 + 1) % 3], self.side[t2][(i2 + 2) % 3]  # sides A->Y, Y->B
        vA, vB, vZ, vY = self.tri[t1][(i1 + 1) % 3], self.tri[t1][(i1 + 2) % 3], self.tri[t1][i1], self.tri[t2][i2]
        lab = lambda s: self.edge[s[0]][2] if s[1] > 0 else inv(self.edge[s[0]][2])
        val = lambda s: s[1] * self.edge[s[0]][3]
        f = self.ne
        self.ne += 1
        # new triangles (Z, A, Y) and (Y, B, Z); new edge f from Y to Z
        u1, u2 = self.nt, self.nt + 1
        self.nt += 2
        q1, q2 = self._sgn(("Z", "A", "Y"), order), self._sgn(("Y", "B", "Z"), order)
        m = q1 - val(sA) - val(rA)
        assert -m == q2 - val(rB) - val(sB), "marking of the new edge"
        self.edge[f] = [vY, vZ, mul(lab(rB), lab(sB)), m, False]
        self._layer([(t1, n1), (t2, n2)], [(u1, ["Z", "A", "Y"]), (u2, ["Y", "B", "Z"])], X, order)
        for t in (t1, t2):
            del self.tri[t], self.side[t]
        del self.edge[e]
        self.tri[u1], self.side[u1] = [vZ, vA, vY], [rA, (f, 1), sA]  # sides: A->Y, Y->Z, Z->A
        self.tri[u2], self.side[u2] = [vY, vB, vZ], [sB, (f, -1), rB]  # B->Z, Z->Y, Y->B
        return f

    def star(self, v):
        return [t for t, c in self.tri.items() if v in c]

    def can_remove(self, v):
        st = self.star(v)
        if len(st) != 3 or any(self.tri[t].count(v) != 1 for t in st):
            return False
        return abs(sum(self.msum(t) for t in st)) == 1

    def remove(self, v, X=None):
        st = self.star(v)
        t = st[0]
        ring = []
        names = {}
        for k in range(3):
            i = self.tri[t].index(v)
            nm = [None] * 3
            nm[i], nm[(i + 1) % 3], nm[(i + 2) % 3] = "V", k, (k + 1) % 3
            names[t] = nm
            ring.append((self.tri[t][(i + 1) % 3], self.side[t][i]))  # outer side k -> k+1
            e = self.side[t][(i + 1) % 3][0]  # side from corner k+1 to v
            nxt = [s for s in st if s != t and any(x[0] == e for x in self.side[s])]
            t = nxt[0]
        assert t == st[0]
        orders = self._orders((0, 1, 2, "V"), [(names[s], self.cyc(s)) for s in st])
        u = self.nt
        self.nt += 1
        self._layer([(s, names[s]) for s in st], [(u, [0, 1, 2])], X, orders[0])
        spokes = {e for s in st for e, _ in self.side[s]} - {r[1][0] for r in ring}
        for s in st:
            del self.tri[s], self.side[s]
        for e in spokes:
            del self.edge[e]
        self.tri[u] = [r[0] for r in ring]
        self.side[u] = [ring[1][1], ring[2][1], ring[0][1]]
        self.check()

    def run(self, moves, X=None):
        out = []
        for mv in moves:
            if mv[0] == "op":
                out.append((mv[1], self.op(mv[1], mv[2], X)))
            elif mv[0] == "flip":
                self.flip(mv[1], mv[2], X)
            else:
                self.remove(mv[1], X)
        self.check()
        return out


def pants():
    """the standard pants: a 7-gon d0 x d1 y d2 y^-1 x^-1 with x = y = 1; loops are the edges 0,1,2 at the vertices 0,1,2"""
    s = Surf()
    d0, d1 = (1,), (2,)
    pos = [(), d0, d0, mul(d0, d1), mul(d0, d1), (), ()]
    ver = [0, 0, 1, 1, 2, 2, 1]
    ids = {}

    def edge(i, j):  # oriented from the smaller vertex; sides of the 7-gon that are glued get one name
        nm = {(0, 1): "d0", (1, 2): "x", (2, 3): "d1", (3, 4): "y", (4, 5): "d2", (6, 5): "y", (0, 6): "x"}
        if ver[i] > ver[j]:
            e, sg = edge(j, i)
            return e, -sg
        if ver[i] == ver[j] and i > j:
            e, sg = edge(j, i)
            return e, -sg
        k = nm.get((i, j), (i, j))
        if k not in ids:
            ids[k] = {"d0": 0, "d1": 1, "d2": 2}.get(k, 3 + sum(isinstance(z, tuple) or z in "xy" for z in ids))
            s.edge[ids[k]] = [ver[i], ver[j], mul(inv(pos[i]), pos[j]), 1, ids[k] < 3]
        return ids[k], 1

    for t, (a, b, c) in enumerate([(0, 1, 2), (4, 5, 6), (2, 3, 4), (0, 2, 4), (0, 4, 6)]):
        s.tri[t] = [ver[a], ver[b], ver[c]]
        s.side[t] = [edge(b, c), edge(c, a), edge(a, b)]
    s.nt, s.ne = 5, 9
    s.check()
    assert len(s.edge) == 9
    return s


def sorted_corners(s, t):
    """corners of a triangle in the order given by the edge orientations"""
    before = {c: 0 for c in range(3)}
    for i, (e, sg) in enumerate(s.side[t]):
        a, b = (i + 1) % 3, (i + 2) % 3
        before[b if sg > 0 else a] += 1
    o = sorted(range(3), key=lambda c: before[c])
    assert [before[c] for c in o] == [0, 1, 2], "cyclic triangle"
    return o


def product_piece(X):
    """P x P'; returns the six seams (type 0: c_i x P', type 1: P x d_j) as marked surfaces"""
    base = pants()
    order = {t: sorted_corners(base, t) for t in base.tri}
    seams = [[pants() for _ in range(3)] for _ in range(2)]
    for ty in seams:
        for s in ty:
            s.R = {t: {} for t in s.tri}
    paths = []
    for up in itertools.combinations(range(4), 2):
        i = j = 0
        p = [(0, 0)]
        for k in range(4):
            if k in up:
                i += 1
            else:
                j += 1
            p.append((i, j))
        paths.append(tuple(p))
    half = {}
    P = {(a, b, p): X.new() for a in base.tri for b in base.tri for p in paths}

    def opposite(t, k):
        """edge of t opposite the k-th corner in sorted order"""
        return base.side[t][order[t][k]][0]

    for (a, b, path), pen in P.items():
        for k in range(5):
            rest = [q for q in range(5) if q != k]
            pts = [path[q] for q in rest]
            I, J = sorted({p[0] for p in pts}), sorted({p[1] for p in pts})
            if len(I) == 3 and len(J) == 3:
                key = ("in", a, b, tuple(pts))
            elif len(I) == 2:
                miss = ({0, 1, 2} - set(I)).pop()
                e = opposite(a, miss)
                loc = tuple((I.index(x), y) for x, y in pts)
                if e < 3:  # boundary loop c_e times triangle b
                    r = [y for (x, y) in loc if (1 - x, y) in loc][0]
                    at = {("lo" if x == 0 else "hi", y) if y == r else y: rest[q] for q, (x, y) in enumerate(loc)}
                    c = order[b][r]
                    o = [order[b].index((c + 1) % 3), order[b].index((c + 2) % 3)]
                    seams[0][e].R[b][c] = (pen, (at[("lo", r)], at[("hi", r)], at[o[0]], at[o[1]]))
                    continue
                key = ("A", e, b, loc)
            else:
                miss = ({0, 1, 2} - set(J)).pop()
                e = opposite(b, miss)
                loc = tuple((x, J.index(y)) for x, y in pts)
                if e < 3:
                    r = [x for (x, y) in loc if (x, 1 - y) in loc][0]
                    at = {("lo" if y == 0 else "hi", x) if x == r else x: rest[q] for q, (x, y) in enumerate(loc)}
                    c = order[a][r]
                    o = [order[a].index((c + 1) % 3), order[a].index((c + 2) % 3)]
                    seams[1][e].R[a][c] = (pen, (at[("lo", r)], at[("hi", r)], at[o[0]], at[o[1]]))
                    continue
                key = ("B", a, e, loc)
            if key in half:
                X.join(half.pop(key), (pen, tuple(rest)))
            else:
                half[key] = (pen, tuple(rest))
    assert not half, "product does not close up"
    return seams[0] + seams[1]


# ---------- searching moves (on copies without records) ----------
def fix_marking(s, want, rng, limit=200000):
    """moves 'op' that turn the markings of s into want (dict edge -> m2). Best-first search."""
    import heapq
    es = sorted(want)
    s0 = tuple(s.edge[e][3] for e in es)
    goal = tuple(want[e] for e in es)
    assert all((a - b) % 2 == 0 for a, b in zip(s0, goal))
    ix = {e: i for i, e in enumerate(es)}
    tris = [[(ix[e], sg) for e, sg in s.side[t]] for t in s.tri]
    inc = {i: [(t, sg) for t, L in enumerate(tris) for k, sg in L if k == i] for i in range(len(es))}
    dist = lambda x: sum(abs(a - b) for a, b in zip(x, goal)) // 2
    heap = [(dist(s0), 0, s0)]
    came = {s0: None}
    cnt = 0
    while heap:
        _, _, x = heapq.heappop(heap)
        if x == goal:
            mv = []
            while came[x]:
                x, m = came[x]
                mv.append(m)
            return mv[::-1]
        sums = [sum(sg * x[k] for k, sg in L) for L in tris]
        for i in range(len(es)):
            for d in (1, -1):
                if all(sums[t] == (-1 if sg * d > 0 else 1) for t, sg in inc[i]):
                    y = x[:i] + (x[i] + 2 * d,) + x[i + 1:]
                    if y not in came:
                        came[y] = (x, ("op", es[i], d))
                        cnt += 1
                        heapq.heappush(heap, (dist(y), cnt, y))
        if cnt > limit:
            raise RuntimeError("marking not reached")
    raise RuntimeError("marking impossible")


def arcs(s, tr=lambda v, w, l: (v, w, l)):
    """the interior edges as a dictionary from normalized arcs to (edge, sign)"""
    o = {}
    for e, (v, w, l, m, b) in s.edge.items():
        if not b:
            a = tr(v, w, l)
            r = (a[1], a[0], inv(a[2]))
            o[min(a, r)] = (e, 1 if a <= r else -1)
    return o


def twisted(A, loops, j):
    """arc set after twisting: label -> loop_v^-j_v . label . loop_w^j_w"""
    o = {}
    for (v, w, l), (e, sg) in A.items():
        a = (v, w, mul(power(loops[v], -j[v]), l, power(loops[w], j[w])))
        r = (w, v, inv(a[2]))
        o[min(a, r)] = (e, sg if a <= r else -sg)
    return o


def canon(A, loops, span=3):
    best = None
    vs = sorted(loops)
    for js in itertools.product(range(-span, span + 1), repeat=len(vs)):
        T = twisted(A, loops, dict(zip(vs, js)))
        k = (sum(len(a[2]) for a in T), tuple(sorted(T)))
        if best is None or k < best[0]:
            best = (k, dict(zip(vs, js)))
    return best


def flip_path(s, tr, target, loops, depth=60, cap=40000, span=3):
    """flips that bring the arcs of s (seen through tr) to target up to twists at the boundary; returns moves, and the twist"""
    import heapq
    goal, jt = canon(target, loops, span)
    k0, _ = canon(arcs(s, tr), loops, span)
    seen = {k0}
    heap = [(k0[0], 0, s.copy(), [])]
    n = 0
    while heap:
        _, _, x, mv = heapq.heappop(heap)
        k, js = canon(arcs(x, tr), loops, span)
        if k == goal:
            return mv, {v: js[v] - jt[v] for v in js}
        if len(mv) >= depth:
            continue
        for e in sorted(x.edge):
            if x.edge[e][4] or not x.flip_choices(e):
                continue
            y = x.copy()
            y.flip(e, 0)
            c = canon(arcs(y, tr), loops, span)[0]
            if c not in seen and len(seen) < cap:
                seen.add(c)
                n += 1
                heapq.heappush(heap, (c[0] + len(mv) + 1, n, y, mv + [("flip", e, 0)]))
    raise RuntimeError("flip path not found")


def removal_moves(s, v, rng, tries=4000):
    """moves after which the interior vertex v is gone"""
    for z in range(tries):
        x = s.copy()
        mv = []
        for step in range(9):
            if x.can_remove(v):
                return mv + [("rem", v)]
            es = [e for e, d in x.edge.items() if not d[4]]
            touching = [e for e in es if v in x.edge[e][:2]]
            e = rng.choice(touching if rng.random() < 0.85 else es)
            if rng.random() < 0.25:
                d = rng.choice((1, -1))
                if x.can_op(e, d):
                    mv.append(("op", e, d))
                    x.op(e, d)
                continue
            n = x.flip_choices(e)
            if n:
                c = rng.randrange(n)
                mv.append(("flip", e, c))
                x.flip(e, c)
    raise RuntimeError("vertex not removed")


def match(X, s, r, amap, eps, vertexmap=None):
    """glue the finished layers: every triangle of s to the triangle of r with the same arcs. amap: edge of s -> (edge of r, sign)"""
    key = {}
    for t, sd in r.side.items():
        for rot in range(3):
            key[tuple(sd[(rot + i) % 3] for i in range(3))] = (t, [(rot + i) % 3 for i in range(3)])
            back = [(sd[(rot - i) % 3][0], -sd[(rot - i) % 3][1]) for i in range(3)]
            key[tuple(back)] = (t, [(rot - i) % 3 for i in range(3)])
    used = set()
    for t, sd in s.side.items():
        im = tuple((amap[e][0], sg * amap[e][1]) for e, sg in sd)
        u, cor = key[im]
        assert u not in used
        used.add(u)
        for c in range(3):
            p, (lo, hi, x, y) = s.R[t][c]
            q, (lo2, hi2, x2, y2) = r.R[u][cor[c]]
            if eps < 0:
                lo2, hi2 = hi2, lo2
            if (cor[c] + 1) % 3 != cor[(c + 1) % 3]:
                x2, y2 = y2, x2
            X.join((p, (lo, hi, x, y)), (q, (lo2, hi2, x2, y2)))
    assert len(used) == len(r.tri)


# ---------- the gluing data ----------
def psi_inverse(tw):
    """images of al, be under the inverse of the product of twists tw = [(kind, n)]: kind a: be -> be.al^n, kind b: al -> al.be^n"""
    a, b = (1,), (2,)
    for kind, n in reversed(tw):
        im = [(1,), mul((2,), power((1,), -n))] if kind == "a" else [mul((1,), power((2,), -n)), (2,)]
        a, b = subst(a, im), subst(b, im)
    return a, b


def odd3(a, b, c):
    return not (b == (a + 1) % 3 and c == (b + 1) % 3)


def slot_other(h):
    s, r = divmod(h, 3)
    a, t, i = s // 6, (s // 3) % 2, s % 3
    return 3 * (a * 6 + 3 + r) + i if t == 0 else 3 * (a * 6 + r) + i


class Gluing:
    """bars: dicts s, s2, cross, eps, and pi, k (three shears) or u,p,q,u2,p2,q2, k = [ext, self, self2]"""

    def __init__(self, bars):
        self.bars = bars
        self.mate, self.k, self.eps = {}, {}, {}
        for b in bars:
            if not b["cross"]:
                ms = [(3 * b["s"] + x, 3 * b["s2"] + b["pi"][x], b["k"][x], b["eps"]) for x in range(3)]
            else:
                ms = [(3 * b["s"] + b["u"], 3 * b["s2"] + b["u2"], b["k"][0], b["eps"]),
                      (3 * b["s"] + b["p"], 3 * b["s"] + b["q"], b["k"][1], 1),
                      (3 * b["s2"] + b["p2"], 3 * b["s2"] + b["q2"], b["k"][2], 1)]
            for h, g, k, e in ms:
                self.mate[h], self.mate[g] = g, h
                for z in (h, g):
                    self.k[z], self.eps[z] = k, e
        self.poly, self.own, self.nb, seen = [], {}, {}, set()
        for h in sorted(self.mate):
            if h in seen:
                continue
            P, F, L, g = [], (1, 0), (0, 1), h
            while True:
                P.append(g)
                self.own[g], self.nb[g] = F, L
                m, e, k = self.mate[g], self.eps[g], self.k[g]
                F2 = tuple(e * x for x in F)
                L2 = tuple(e * (k * x - y) for x, y in zip(F, L))
                self.own[m], self.nb[m] = F2, L2
                seen |= {g, m}
                g, F, L = slot_other(m), L2, F2
                if g == h:
                    assert (F, L) == ((1, 0), (0, 1)), "monodromy"
                    break
            self.poly.append(P)


def build(bars, ell=None, seed=1):
    """ell: dict first half of a cap -> slope (fibre part, cuff part) as in the presentation; default zero"""
    G = Gluing(bars)
    corr = layers(G, None, {}, seed)[1]
    start = {h: h in corr for h in G.mate}
    twist = {}
    for P in G.poly:
        have = [0, 0]
        for h in P:
            v = corr[h] if start[h] else [-x for x in corr[G.mate[h]]]
            have = [x + y for x, y in zip(have, v)]
        want = (ell or {}).get(P[0], (0, 0))
        d = [x - y for x, y in zip(want, have)]
        s = [h if start[h] else G.mate[h] for h in P[:2]]
        sg = [1 if start[h] else -1 for h in P[:2]]
        u, v = G.own[s[0]], G.own[s[1]]
        det = u[0] * v[1] - u[1] * v[0]
        assert abs(det) == 1
        x, y = (d[0] * v[1] - d[1] * v[0]) * det, (u[0] * d[1] - u[1] * d[0]) * det
        for h, n in ((s[0], sg[0] * x), (s[1], sg[1] * y)):
            twist[h] = twist.get(h, 0) + n
    X, corr2 = layers(G, Complex4(), twist, seed)
    for P in G.poly:
        have = [0, 0]
        for h in P:
            v = corr2[h] if start[h] else [-x for x in corr2[G.mate[h]]]
            have = [x + y for x, y in zip(have, v)]
        assert tuple(have) == tuple((ell or {}).get(P[0], (0, 0))), "slope"
    return X, G


def layers(G, X, twist, seed):
    """twist[h] = n: add n times the fibre of the strip that starts at h to the slope of its cap"""
    rng = random.Random(seed)
    bars = G.bars
    corr = {}
    seams = product_piece(Complex4() if X is None else X) + product_piece(Complex4() if X is None else X)
    strips = {}  # half at the start -> list of flip tetrahedra in order

    def points(h, rec):
        facet, start_is_i, n = rec
        F, L = G.own[h], G.nb[h]
        at = lambda pos, hei: tuple(pos * l + hei * f for l, f in zip(L, F))
        if start_is_i:  # i at the start: heights 0,1 ; j: n+1, n+2
            return facet, (at(0, 0), at(0, 1), at(1, n + 1), at(1, n + 2))
        return facet, (at(1, n), at(1, n + 1), at(0, 0), at(0, 1))

    def note(out, s, seam):
        for e, rec in out:
            if rec is not None and X is not None:
                h = 3 * seam + e
                strips.setdefault(h, []).append(points(h, rec))

    for b in bars:
        S, T = seams[b["s"]], seams[b["s2"]]
        ep = b["eps"]
        if not b["cross"]:
            pi = b["pi"]
            g = {0: (), 1: (), 2: ()}
            dd = [(1,), (2,), (-2, -1)]
            if ep == 1 and not odd3(*pi):
                g[2] = dd[pi[1]]
            if ep == -1 and odd3(*pi):
                g[2] = inv(dd[pi[1]])
            im = [mul(g[r], power(dd[pi[r]], -ep), inv(g[r])) for r in range(3)]
            assert mul(*im) == ()
            tr = lambda v, w, l: (pi[v], pi[w], mul(inv(g[v]), subst(l, im), g[w]))
            loops = {v: dd[v] for v in range(3)}
            tgt = arcs(T)
            mv, j = flip_path(S, tr, tgt, loops)
            note(S.run(mv, X), S, b["s"])
            A = twisted(arcs(S, tr), loops, j)
            assert set(A) == set(tgt)
            amap = {e: (tgt[a][0], sg * tgt[a][1]) for a, (e, sg) in A.items()}
            for r in range(3):
                amap[r] = (pi[r], -ep)
            # section change: integer cocycle with z(d_r) = -k_r, and rotations f at the vertices
            zl = lambda w: sum((-b["k"][abs(x) - 1]) * (1 if x > 0 else -1) for x in w)
            sg0 = lambda e: ep * amap[e][1] * T.edge[amap[e][0]][3]
            best = None
            inner = [e for e in S.edge if not S.edge[e][4]]
            for f in itertools.product(range(-8, 9), repeat=2):
                ff = (0,) + f
                D = sum(abs(sg0(e) + 2 * (zl(S.edge[e][2]) + ff[S.edge[e][1]] - ff[S.edge[e][0]]) - S.edge[e][3]) for e in inner)
                if best is None or D < best[0]:
                    best = (D, ff)
            ff = [x - twist.get(3 * b["s"] + r, 0) for r, x in enumerate(best[1])]
            for r in range(3):
                h = 3 * b["s"] + r
                corr[h] = [-ff[r] * x + j[pi[r]] * y for x, y in zip(G.own[h], G.nb[G.mate[h]])]
            want = {e: sg0(e) + 2 * (zl(S.edge[e][2]) + ff[S.edge[e][1]] - ff[S.edge[e][0]]) for e in S.edge}
            for r in range(3):
                assert want[r] == -2 * b["k"][r] - 1
            note(S.run(fix_marking(S, want, rng), X), S, b["s"])
            if X is not None:
                match(X, S, T, amap, ep)
            continue
        # crossed bar: close both pants to once-holed tori
        al, be = (1,), (2,)
        ia, ib = psi_inverse(b.get("psi", []))
        states = []
        for seam, Q, (u, p, q), k, side in ((b["s"], S, (b["u"], b["p"], b["q"]), b["k"][1], 0), (b["s2"], T, (b["u2"], b["p2"], b["q2"]), b["k"][2], 1)):
            # loops: m_p + m_q = -k, and at the first side also the outer loop
            want = {e: d[3] for e, d in Q.edge.items()}
            x = Q.copy()
            cur = None
            for extra in range(-6, 7):  # distribute the change between p and q
                w = dict(want)
                w[p] = want[p] + 2 * extra
                w[q] = -2 * k - w[p]
                if side == 0:
                    w[u] = -2 * b["k"][0] - 1
                # interior edges: any marking that fits; search over small changes by cocycles f
                z = {u: 0, p: 0, q: 0}
                for m in reach_loops(x, {r: w[r] for r in (u, p, q)}):
                    if cur is None or len(m) < len(cur):
                        cur = m
            note(Q.run(cur, X), Q, seam)
            assert Q.edge[p][3] + Q.edge[q][3] == -2 * k
            # relabel into the group of the once-holed torus; heights in f-units
            if side == 0:
                xp, xq, hq = ia, mul(ib, inv(ia), inv(ib)), ib
                hu = inv(ia) if odd3(u, p, q) else ()
            else:
                bb = power(be, ep)
                xp, xq, hq = bb, mul(al, inv(bb), inv(al)), al
                hu = inv(be) if odd3(u, p, q) == (ep == 1) else ()
            order = odd3(u, p, q)
            xu = inv(mul(xq, xp)) if order else inv(mul(xp, xq))
            im = [None] * 3
            im[u], im[p], im[q] = xu, xp, xq
            assert mul(im[0], im[1], im[2]) == ()
            C = mul(al, be, inv(al), inv(be))
            want_u = inv(C) if side == 0 else power(C, ep)
            assert mul(inv(hu), xu, hu) == want_u, "outer loop"
            hh = {u: hu, p: (), q: hq}
            zz = {u: -k, p: 0, q: k}
            for e, d in Q.edge.items():
                lab = d[2]
                d[3] = d[3] + 2 * sum(zz[abs(y) - 1] * (1 if y > 0 else -1) for y in lab)
                d[2] = mul(inv(hh[d[0]]), subst(lab, im), hh[d[1]])
            assert Q.edge[p][3] == -Q.edge[q][3] and Q.edge[p][2] == inv(Q.edge[q][2])
            for t in Q.tri:  # glue loop q to the inverse of loop p, vertices u -> 0, p,q -> 1
                Q.side[t] = [(p, -sg) if e == q else (e, sg) for e, sg in Q.side[t]]
                Q.tri[t] = [0 if v == u else 1 for v in Q.tri[t]]
            del Q.edge[q]
            for e, d in Q.edge.items():
                d[0], d[1] = [0 if v == u else 1 for v in d[:2]]
            Q.edge[p][4] = False
            Q.outer = u
            Q.check()
            mv = removal_moves(Q, 1, rng)
            Q.run(mv, X)
            states.append(Q)
        S, T = states
        loops = {0: mul(al, be, inv(al), inv(be))}
        same = lambda v, w, l: (v, w, l)
        tgt = arcs(T)
        mv, j = flip_path(S, same, tgt, loops, span=8)
        S.run(mv, X)
        A = twisted(arcs(S), loops, j)
        amap = {e: (tgt[a][0], sg * tgt[a][1]) for a, (e, sg) in A.items()}
        amap[S.outer] = (T.outer, -ep)
        sg0 = lambda e: ep * amap[e][1] * T.edge[amap[e][0]][3]
        assert sg0(S.outer) == S.edge[S.outer][3], "outer loop of the crossed bar"
        best = None
        inner = [e for e in S.edge if e != S.outer]
        ab = lambda w: [sum((x > 0) - (x < 0) for x in w if abs(x) == g) for g in (1, 2)]
        u1, u2 = ab(ia)
        zz = lambda a0, b0, w: a0 * ab(w)[0] + b0 * (u1 * ab(w)[1] - u2 * ab(w)[0])
        for a0 in range(-14, 15):
            for b0 in range(-14, 15):
                D = sum(abs(sg0(e) + 2 * zz(a0, b0, S.edge[e][2]) - S.edge[e][3]) for e in inner)
                if best is None or D < best[0]:
                    best = (D, a0, b0)
        hp, hq, hu = 3 * b["s"] + b["p"], 3 * b["s2"] + b["p2"], 3 * b["s"] + b["u"]
        a0 = best[1] - ep * twist.get(hq, 0)
        b0 = best[2] + twist.get(hp, 0)
        # a rotation at the outer strip is absorbed by the bar letter t (its fibre is central in the bar group)
        corr[hu] = [-j[0] * (y + b["k"][1] * x) + twist.get(hu, 0) * x for x, y in zip(G.own[hu], G.nb[hu])]
        corr[hp] = [b0 * x for x in G.own[hp]]
        corr[hq] = [-a0 * ep * x for x in G.own[hq]]
        want = {e: sg0(e) + 2 * zz(a0, b0, S.edge[e][2]) for e in S.edge}
        S.run(fix_marking(S, want, rng), X)
        if X is not None:
            match(X, S, T, amap, ep)

    if X is None:
        return None, corr
    # fold the caps
    def forward(h):
        """flip tetrahedra met when the strip is crossed from half h to its mate"""
        a, c = strips.get(h, []), strips.get(G.mate[h], [])
        return a + c[::-1]

    def norm(pts):
        m = min(pts)
        return tuple(sorted(tuple(x - y for x, y in zip(p, m)) for p in pts))

    for P in G.poly:
        L = [f for h in P for f in forward(h)]
        while L:
            for i in range(len(L)):
                A, B = L[i], L[(i + 1) % len(L)]
                if len(L) > 1 and norm(A[1]) == norm(B[1]):
                    ma, mb = min(A[1]), min(B[1])
                    at = {tuple(x - y for x, y in zip(p, mb)): v for p, v in zip(B[1], B[0][1])}
                    X.join(A[0], (B[0][0], tuple(at[tuple(x - y for x, y in zip(p, ma))] for p in A[1])))
                    for z in sorted({i, (i + 1) % len(L)}, reverse=True):
                        L.pop(z)
                    break
            else:
                raise RuntimeError(f"cap does not fold, {len(L)} tetrahedra left")
    assert X.open_facets() == 0
    return X, corr


def reach_loops(s, goal, limit=60000):
    """yields one shortest-ish list of ops after which the boundary loops have the markings goal (interior edges free)"""
    import heapq
    es = sorted(s.edge)
    ix = {e: i for i, e in enumerate(es)}
    s0 = tuple(s.edge[e][3] for e in es)
    tris = [[(ix[e], sg) for e, sg in s.side[t]] for t in s.tri]
    inc = {i: [(t, sg) for t, L in enumerate(tris) for k, sg in L if k == i] for i in range(len(es))}
    dist = lambda x: sum(abs(x[ix[e]] - v) for e, v in goal.items())
    if any((s0[ix[e]] - v) % 2 for e, v in goal.items()):
        return
    heap = [(dist(s0), 0, s0)]
    came = {s0: None}
    cnt = 0
    while heap:
        _, n, x = heapq.heappop(heap)
        if dist(x) == 0:
            mv = []
            while came[x]:
                x, m = came[x]
                mv.append(m)
            yield mv[::-1]
            return
        sums = [sum(sg * x[k] for k, sg in L) for L in tris]
        for i in range(len(es)):
            for d in (1, -1):
                if all(sums[t] == (-1 if sg * d > 0 else 1) for t, sg in inc[i]):
                    y = x[:i] + (x[i] + 2 * d,) + x[i + 1:]
                    if y not in came:
                        came[y] = (x, ("op", es[i], d))
                        cnt += 1
                        heapq.heappush(heap, (3 * dist(y) + sum(abs(a - b) for a, b in zip(y, s0)), cnt, y))
        if cnt > limit:
            return


def parse(text):
    """bars and slopes from the output of the group search"""
    bars, ell = [], {}
    for ln in text.splitlines():
        w = ln.split()
        if ln.startswith("  bar"):
            bars.append(dict(cross=False, s=int(w[1]), s2=int(w[2]), pi=[int(c) for c in w[3]], eps=int(w[4][1:]), k=[int(x) for x in w[5][1:].split(",")]))
        elif ln.startswith("  crossed"):
            s, a = w[1].split(":")
            s2, c = w[2].split(":")
            psi = [(x[0], int(x[1:])) for x in __import__("re").findall(r"[ab]-?[0-9]+", w[5][3:] if len(w) > 5 else "")]
            bars.append(dict(cross=True, s=int(s), u=int(a[0]), p=int(a[1]), q=int(a[2]), s2=int(s2), u2=int(c[0]), p2=int(c[1]), q2=int(c[2]), eps=int(w[3][1:]), k=[int(x) for x in w[4][1:].split(",")], psi=psi))
        elif ln.startswith("  caps"):
            for x in w[1:]:
                h, n, r, l = x.split(":")
                ell[int(h)] = tuple(int(y) for y in l.split(","))
    return bars, ell


if __name__ == "__main__":
    import sys
    import traceback
    ok = 0
    for bl in open(sys.argv[1]).read().split("CONF")[1:]:
        try:
            X, G = build(*parse(bl))
            ok += 1
            print("built", len(X.g), "pentachora, Euler number", X.euler(), "caps", [len(P) for P in G.poly], flush=True)
        except Exception as e:
            print("failed:", type(e).__name__, e, traceback.format_exc().splitlines()[-3].strip(), flush=True)
    print("built", ok)
