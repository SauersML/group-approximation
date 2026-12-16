#!/usr/bin/env python3
"""Numbers for op-fewest-faces-with-given-mirrors (standard library only).

For each irreducible finite reflection group (Coxeter diagram):
  rays   = sum over nodes a of |W|/|W without a|
  extra  = least total orbit length of a set of pairs {k,l} that meets every
           triple with one node in each of the three arms of the diagram
           (0 for diagrams without a branch)
  bound  = 1 + rays + extra
  ring k = number of nonempty faces of the hull of the orbit of omega_k,
           counted by connected node sets J that contain k (Wythoff):
           the face has stabiliser W_J x W_(nodes not joined to J)
For E6 with central symmetry: 1 + rays + the pairs {1,6},{3,5},{1,5},{3,6},
and the inequalities between inner products that force these pairs.
"""
import itertools
from fractions import Fraction
from math import factorial


def diagram(t, n):
    """edges {(i,j): m} on nodes 1..n (Bourbaki numbering for D and E)"""
    if t == "D":
        e = {(i, i + 1): 3 for i in range(1, n - 1)}
        e[n - 2, n] = 3
        return e
    if t == "E":
        e = {(1, 3): 3, (3, 4): 3, (2, 4): 3}
        for i in range(4, n):
            e[i, i + 1] = 3
        return e
    e = {(i, i + 1): 3 for i in range(1, n)}
    if t == "B":
        e[n - 1, n] = 4
    if t == "H":
        e[1, 2] = 5
    if t == "F":
        e[2, 3] = 4
    if t == "I":                            # n is the order of the rotation
        e = {(1, 2): n}
    return e


def neighbours(e, v):
    return {a + b - v for a, b in e if v in (a, b)}


def comps(nodes, e):
    nodes = set(nodes)
    out = []
    while nodes:
        c, todo = set(), [min(nodes)]
        while todo:
            v = todo.pop()
            if v in c:
                continue
            c.add(v)
            todo += [w for w in neighbours(e, v) if w in nodes]
        nodes -= c
        out.append(frozenset(c))
    return out


def order1(c, e):
    n = len(c)
    ed = {k: m for k, m in e.items() if k[0] in c and k[1] in c}
    br = [v for v in c if len(neighbours(ed, v)) == 3]
    if br:
        arms = sorted(len(a) for a in comps(c - {br[0]}, ed))
        if arms[:2] == [1, 1]:
            return 2 ** (n - 1) * factorial(n)
        assert arms[:2] == [1, 2], arms
        return {6: 51840, 7: 2903040, 8: 696729600}[n]
    big = [(k, m) for k, m in ed.items() if m > 3]
    if not big:
        return factorial(n + 1)
    (k, m), = big
    if n == 2:
        return 2 * m
    end = any(len(neighbours(ed, v)) == 1 for v in k)
    if m == 4:
        return 2 ** n * factorial(n) if end else 1152
    return {3: 120, 4: 14400}[n]


def order(nodes, e):
    r = 1
    for c in comps(nodes, e):
        r *= order1(c, e)
    return r


def ring(k, S, e):
    W = order(S, e)
    tot = 1 + W // order(S - {k}, e)        # the polytope and the vertices
    for r in range(1, len(S)):
        for J in itertools.combinations(sorted(S), r):
            J = set(J)
            if k in J and len(comps(J, e)) == 1:
                near = set().union(*(neighbours(e, v) for v in J)) - J
                tot += W // order(S - near, e)
    return tot


def extra(S, e):
    br = [v for v in S if len(neighbours(e, v)) == 3]
    if not br:
        return 0, ()
    W = order(S, e)
    A = comps(S - {br[0]}, e)
    pairs = [frozenset((a, b)) for X, Y in itertools.combinations(A, 2)
             for a in X for b in Y]
    cost = {p: W // order(S - p, e) for p in pairs}
    triples = [t for t in itertools.product(*A)]
    best = [None, None]

    def rec(chosen, c):                     # branch on an unmet triple
        if best[0] is not None and c >= best[0]:
            return
        for t in triples:
            ps = [frozenset(q) for q in itertools.combinations(t, 2)]
            if not any(p in chosen for p in ps):
                for p in ps:
                    rec(chosen | {p}, c + cost[p])
                return
        best[0], best[1] = c, chosen
    rec(frozenset(), 0)
    return best[0], tuple(sorted(tuple(sorted(p)) for p in best[1]))


def inverse(M):
    n = len(M)
    A = [r[:] + [Fraction(int(i == j)) for j in range(n)]
         for i, r in enumerate(M)]
    for c in range(n):
        q = next(r for r in range(c, n) if A[r][c])
        A[c], A[q] = A[q], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def main():
    todo = [("A", n) for n in range(2, 9)] + [("B", n) for n in range(2, 9)]
    todo += [("D", n) for n in range(4, 11)] + [("E", 6), ("E", 7), ("E", 8)]
    todo += [("F", 4), ("H", 3), ("H", 4), ("I", 5), ("I", 7), ("I", 12)]
    for t, n in todo:
        e = diagram(t, n)
        S = set(range(1, (2 if t == "I" else n) + 1))
        W = order(S, e)
        rays = sum(W // order(S - {a}, e) for a in S)
        x, which = extra(S, e)
        rings = [ring(k, S, e) for k in sorted(S)]
        b = 1 + rays + x
        note = "attained by ring " + str(rings.index(b) + 1) if b in rings \
            else "NOT ATTAINED BY A RING"
        print(t, n, "order", W, "rays", rays, "extra", x, which, "bound", b,
              note, "3^n", 3 ** len(S))
        if t == "D":
            assert b == 3 ** n
        if t in "EF":
            print("    all rings", rings)
    e = diagram("E", 6)
    S = set(range(1, 7))
    W = order(S, e)
    ps = [(1, 6), (3, 5), (1, 5), (3, 6)]
    c = [W // order(S - set(p), e) for p in ps]
    rays = sum(W // order(S - {a}, e) for a in S)
    print("E6 centrally symmetric: pairs", dict(zip(ps, c)), "sum",
          1 + rays + sum(c), "ring 2 =", ring(2, S, e))
    G = inverse([[Fraction(2 if i == j else
                           -1 if (min(i, j), max(i, j)) in e else 0)
                  for j in range(1, 7)] for i in range(1, 7)])
    s = {1: 6, 6: 1, 3: 5, 5: 3, 2: 2, 4: 4}
    for k, l in ps:
        for a, b in ((k, l), (l, k)):
            u, v = G[b - 1][s[a] - 1], G[b - 1][a - 1]
            print("   <w%d,w%d> = %s > <w%d,w%d> = %s" % (b, s[a], u, b, a, v),
                  u > v)
            assert u > v


main()
