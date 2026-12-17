# Exact checks on all graphs with at most NMAX vertices and all target sets.
# A state: vertices with a size, a mark (0 or 1) and edges. A vertex of size
# >= R is locked. Process: pick an unlocked vertex with at most D neighbours,
# merge it into each neighbour with probability s, otherwise delete it.
# V = smallest mean number of marked vertices that are left at the end.
# (1) sum over adjacent pairs, not both locked, of (V(merged) - V)^+ <= dV/ds
# (2) two locked vertices: V(merged) <= V
# (3) adjacent pairs merge at rate 1 (locked pairs at rate 10): the mean
#     number of locked marked vertices at time t is at most V(start, s), t = s
import itertools
import sys
from functools import lru_cache

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4


def canon(vs, adj):
    n = len(vs)
    order = sorted(range(n), key=lambda i: (vs[i], bin(adj[i]).count("1")))
    pos = {v: k for k, v in enumerate(order)}
    new = []
    for v in order:
        m = 0
        for w in range(n):
            if adj[v] >> w & 1:
                m |= 1 << pos[w]
        new.append(m)
    return tuple(vs[v] for v in order), tuple(new)


def drop(vs, adj, c):
    keep = [v for v in range(len(vs)) if v != c]
    pos = {v: k for k, v in enumerate(keep)}
    new = []
    for v in keep:
        m = 0
        for w in keep:
            if adj[v] >> w & 1:
                m |= 1 << pos[w]
        new.append(m)
    return canon([vs[v] for v in keep], new)


def merge(vs, adj, c, z):
    vs, adj = list(vs), list(adj)
    vs[z] = (vs[z][0] + vs[c][0], vs[z][1] | vs[c][1])
    for w in range(len(vs)):
        if adj[c] >> w & 1 and w != z:
            adj[z] |= 1 << w
            adj[w] |= 1 << z
    return drop(vs, adj, c)


def solver(s, D, R):
    @lru_cache(maxsize=None)
    def V(vs, adj):
        best = float(sum(v[1] for v in vs))
        for c in range(len(vs)):
            nb = [z for z in range(len(vs)) if adj[c] >> z & 1]
            if vs[c][0] >= R or len(nb) > D:
                continue
            val = (1 - s * len(nb)) * V(*drop(vs, adj, c))
            for z in nb:
                val += s * V(*merge(vs, adj, c, z))
            best = min(best, val)
        return best
    return V


def real_mean(start, R, t, steps=40):
    states, todo, moves = {start: 0}, [start], []
    while todo:
        st = todo.pop()
        vs, adj = st
        for a, b in itertools.combinations(range(len(vs)), 2):
            if adj[a] >> b & 1:
                both = vs[a][0] >= R and vs[b][0] >= R
                new = merge(vs, adj, a, b)
                if new not in states:
                    states[new] = len(states)
                    todo.append(new)
                moves.append((states[st], states[new], 10.0 if both else 1.0))
    p = [0.0] * len(states)
    p[0] = 1.0

    def deriv(q):
        d = [0.0] * len(q)
        for i, j, r in moves:
            d[i] -= r * q[i]
            d[j] += r * q[i]
        return d
    h = t / steps
    for _ in range(steps):
        k1 = deriv(p)
        k2 = deriv([x + h / 2 * y for x, y in zip(p, k1)])
        k3 = deriv([x + h / 2 * y for x, y in zip(p, k2)])
        k4 = deriv([x + h * y for x, y in zip(p, k3)])
        p = [x + h / 6 * (a + 2 * b + 2 * c + d)
             for x, a, b, c, d in zip(p, k1, k2, k3, k4)]
    return sum(p[i] * sum(v[1] for v in st[0] if v[0] >= R)
               for st, i in states.items())


h = 1e-6
BIG = {n: [c for k in range(3) for c in itertools.combinations(range(n), k)]
       for n in range(2, NMAX + 1)}
cnt = [0, 0, 0]
bad = [0, 0, 0]
worst = [0.0, 0.0]
for D in (2, 3, 4):
    for s in (0.04, 0.1, 0.2, 0.25):
        for R in range(2, NMAX + 1):
            V, W = solver(s, D, R), solver(s - h, D, R)
            for n in range(2, NMAX + 1):
                pairs = list(itertools.combinations(range(n), 2))
                seen = set()
                for mask in range(1, 1 << len(pairs)):
                    adj = [0] * n
                    for k, (a, b) in enumerate(pairs):
                        if mask >> k & 1:
                            adj[a] |= 1 << b
                            adj[b] |= 1 << a
                    for marks in range(1, 1 << n):
                        for bigs in BIG[n]:
                            vs = [(R if i in bigs else 1, marks >> i & 1)
                                  for i in range(n)]
                            st = canon(vs, adj)
                            if st in seen:
                                continue
                            seen.add(st)
                            v, left = V(*st), 0.0
                            for a, b in pairs:
                                both = st[0][a][0] >= R and st[0][b][0] >= R
                                if both:
                                    cnt[1] += 1
                                    if V(*merge(*st, a, b)) > v + 1e-9:
                                        bad[1] += 1
                                elif st[1][a] >> b & 1:
                                    left += max(0.0, V(*merge(*st, a, b)) - v)
                            right = (v - W(*st)) / h
                            cnt[0] += 1
                            if left > right + 1e-3:
                                bad[0] += 1
                                print("FAILS 1", D, s, R, st, left, right)
                            elif right > 1e-3:
                                worst[0] = max(worst[0], left / right)
                            if n <= 4:
                                x = real_mean(st, R, s)
                                cnt[2] += 1
                                if x > v + 1e-7:
                                    bad[2] += 1
                                    print("FAILS 3", D, s, R, st, x, v)
                                elif v > 1e-9:
                                    worst[1] = max(worst[1], x / v)
            print("done", D, s, R, cnt, bad, flush=True)
print("cases", cnt, "failures", bad, "largest ratios",
      [round(x, 4) for x in worst])
