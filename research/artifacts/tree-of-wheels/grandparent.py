"""A certified upper bound for the number of the square of the grandparent graph.

P: a tree in which each vertex has one parent and d children; each vertex is
joined to its parent and to its grandparent.  In P^2 two vertices are joined
if, seen from their lowest common ancestor, they lie at the depths
(1,0) (2,0) (3,0) (4,0) (1,1) (2,1) or (2,2).

All conductances are whole multiples of 1/ONE and are always rounded DOWN.
A network with smaller conductances has larger resistances, and so has a
finite piece of the graph.  So every resistance found here is an upper bound
for the free resistance in P^2.
"""
import sys
from math import sqrt
ONE = 10**15
TYPES = [(1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (2, 1), (2, 2)]


def words(d, k):
    """descendants of depth <= k, as tuples of child numbers"""
    out, last = [()], [()]
    for _ in range(k):
        last = [w + (i,) for w in last for i in range(d)]
        out += last
    return out


def put(c, a, b, x):
    if x:
        k = (a, b) if a < b else (b, a)
        c[k] = c.get(k, 0) + x


def eliminate(c, keep):
    """remove all vertices outside keep, one after the other, rounding down"""
    nb = {}
    for (a, b), x in c.items():
        nb.setdefault(a, {})[b] = x
        nb.setdefault(b, {})[a] = x
    for p in sorted((v for v in nb if v not in keep), key=lambda v: -len(v)):
        n = nb.pop(p)
        tot = sum(n.values())
        for a in n:
            del nb[a][p]
        l = sorted(n)
        for i, a in enumerate(l):
            for b in l[:i]:
                x = n[a]*n[b]//tot
                if x:
                    nb[a][b] = nb[a].get(b, 0) + x
                    nb[b][a] = nb[a][b]
    return {(a, b): x for a in nb for b, x in nb[a].items() if a < b}


def bound(d, steps):
    W = words(d, 4)
    new = {}       # the edges whose lowest common ancestor is p = ()
    for v in W:
        for w in W:
            if v < w and (v == () or v[0] != w[0]):
                t = (max(len(v), len(w)), min(len(v), len(w)))
                if t in TYPES:
                    put(new, v, w, ONE)

    def shift(c, i):
        return {((i,) + a, (i,) + b): x for (a, b), x in c.items()}

    def total(*nets):
        c = {}
        for n in nets:
            for (a, b), x in n.items():
                put(c, a, b, x)
        return c
    top = set(words(d, 3))
    low = {(0,) + w for w in top}
    D, O = {}, {}
    for _ in range(steps):
        D = eliminate(total(new, *[shift(D, i) for i in range(d)]), top)
    for _ in range(steps):
        c = eliminate(total(new, O, *[shift(D, i) for i in range(1, d)]), low)
        O = {(a[1:], b[1:]): x for (a, b), x in c.items()}
    net = total(new, O, *[shift(D, i) for i in range(d)])
    ends = {(1, 0): ((), (0,)), (2, 0): ((), (0, 0)), (3, 0): ((), (0, 0, 0)),
            (4, 0): ((), (0, 0, 0, 0)), (1, 1): ((0,), (1,)),
            (2, 1): ((0, 0), (1,)), (2, 2): ((0, 0), (1, 0))}
    count = {(a, 0): 1 + d**a for a in (1, 2, 3, 4)}
    count.update({(1, 1): d - 1, (2, 1): (d - 1)*(1 + d), (2, 2): (d - 1)*d})
    deg = 0
    for t, (a, b) in ends.items():
        (x,) = eliminate(net, {a, b}).values()
        deg += count[t]*(-(-ONE*ONE//x))      # rounded up
    return deg, sum(count.values())


if __name__ == "__main__":
    for d, steps in ((2, 4), (2, 8), (2, 16), (2, 30), (3, 6)):
        deg, n = bound(d, steps)
        s = (d - 2 + sqrt((d - 2)**2 + 4*d))/2
        b = ((1 + d)/(1 + s + s/d) + 2*(1 + d*d)/(3 + s))/2 - 1
        up = (deg + 1)//2 - ONE
        print("d", d, "steps", steps, "degree of P^2", n,
              "number of P %.10f" % b, "number of P^2 <= 0.%015d" % up
              if up < ONE else "number of P^2 <= %.10f" % (up/ONE))
        sys.stdout.flush()
