"""Check the geometry and the constants in 'two layers let bounded merger rates percolate'.

1. Level 0: the planned sets on a torus of 6 x 6 squares form a partition, each is a tree,
   and the pairs that should be adjacent are adjacent (P0 = 4 instead of 1000).
2. Crosses: any two crosses of the same square or of neighbouring squares meet; every small
   square lies in at most 6 crosses; bad squares in a 4 x 4 block close at most 8 crosses.
3. The numerical inequalities, for P0 = 1000 and k = 0, ..., 60.
"""
from math import log, exp
from itertools import product


def level0(P0, m=6):
    L0 = 3 * P0
    n = m * L0
    owner = {}
    for x, y in product(range(n), repeat=2):
        sx, sy = x // L0, y // L0
        i, p = divmod(y % L0, 3)              # lower layer: horizontal segments
        cx = next(c % m for c in (sx - 1, sx, sx + 1) if (c % m) % 3 == p)
        owner[x, y, 0] = (cx, sy, i)
        i, q = divmod(x % L0, 3)              # upper layer: vertical segments
        cy = next(c % m for c in (sy - 1, sy, sy + 1) if (c % m) % 3 == q)
        owner[x, y, 1] = (sx, cy, i)
    size, inner, touch = {}, {}, set()
    for (x, y, l), o in owner.items():
        size[o] = size.get(o, 0) + 1
        nb = [((x + 1) % n, y, l), (x, (y + 1) % n, l)] + ([(x, y, 1)] if l == 0 else [])
        for v in nb:
            if owner[v] == o:
                inner[o] = inner.get(o, 0) + 1
            else:
                touch.add(frozenset((o, owner[v])))
    assert len(size) == m * m * P0
    assert all(v == 6 * L0 for v in size.values())
    assert all(inner[o] == 6 * L0 - 1 for o in size)
    # connected: follow the edges inside each set
    seen = set()
    for start in {o: v for v, o in owner.items()}.values():
        o, stack, comp = owner[start], [start], {start}
        while stack:
            x, y, l = stack.pop()
            for v in ((x + 1) % n, y, l), ((x - 1) % n, y, l), (x, (y + 1) % n, l), (x, (y - 1) % n, l), (x, y, 1 - l):
                if owner[v] == o and v not in comp:
                    comp.add(v)
                    stack.append(v)
        assert len(comp) == 6 * L0
        seen |= comp
    assert len(seen) == len(owner)
    pairs = 0
    for sx, sy, i, j in product(range(m), range(m), range(P0), range(P0)):
        for tx, ty in ((sx, sy), ((sx + 1) % m, sy), (sx, (sy + 1) % m)):
            if (tx, ty, j) != (sx, sy, i):
                assert frozenset(((sx, sy, i), (tx, ty, j))) in touch
                pairs += 1
    print("level 0: P0 =", P0, "sets", len(size), "pairs checked", pairs)


def cross(w, a, r):
    X, Y = w[0] * r, w[1] * r
    return {(x, Y + a) for x in range(X - r, X + 2 * r)} | {(X + a, y) for y in range(Y - r, Y + 2 * r)}


def crosses(r=48):
    here = [cross((0, 0), a, r) for a in range(r)]
    assert all(len(S) == 6 * r - 1 for S in here)
    for w in (0, 0), (1, 0), (0, 1), (-1, 0), (0, -1):
        other = [cross(w, b, r) for b in range(r)]
        assert all(S & R for S in here for R in other)
    count = {}
    for w in product(range(-2, 3), repeat=2):
        for a in range(r):
            for s in cross(w, a, r):
                if 0 <= s[0] < r and 0 <= s[1] < r:
                    count[s] = count.get(s, 0) + 1
    assert len(count) == r * r and max(count.values()) <= 6
    worst = 0
    for x, y in product(range(-r, 2 * r - 3), repeat=2):
        block = {(x + i, y + j) for i in range(4) for j in range(4)}
        rows = {(y + j) % r for j in range(4)} | {(x + i) % r for i in range(4)}
        assert all(not (here[a] & block) for a in range(r) if a not in rows)
        worst = max(worst, len(rows))
    print("crosses: r =", r, "in at most", max(count.values()), "crosses; closed by a 4 x 4 block: at most", worst)


def constants(P0=1000, r=48):
    total = log(18 * P0**6)
    assert abs(18 * P0**2 * exp(-total) * P0**4 - 1) < 1e-9
    for k in range(61):
        P = 2**k * P0
        delta = 2400 * log(P) / P
        total += delta
        mu, lam = P // 20, P / 12 * delta / 2
        assert mu * 20 == P and P // 6 >= P / 7 >= mu and P / 7 - mu >= P / 12
        assert 6 * r <= lam / 2 and abs(lam - 100 * log(P)) < 1e-6 * lam
        assert (r - 8) * mu == 2 * P
        beta = r * mu * exp(-lam / 8)
        assert beta <= P**-11.0
        assert 81 * r**4 / 2 * P**-8.0 + P**-11.0 <= (2 * P) ** -4.0
        loss = 441 * ((2 * P) ** -4.0 + 6 * r * P**-4.0) + exp(-mu * delta / 2)
        assert loss <= 2e5 * P**-4.0
    print("constants: total time", round(total, 2))


level0(4)
level0(5)
crosses()
constants()
