# Exact check, on all graphs with at most NMAX vertices, of the inequality
#   sum over adjacent pairs of (V(merged) - V)^+  <=  d/ds V
# where V is the smallest mean number of surviving citizens in the process:
# pick a vertex with at most D neighbours and cluster size < R, merge it into
# each neighbour with probability s, otherwise delete it.
import itertools
import sys
from functools import lru_cache

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5


def canon(sizes, adj):
    order = sorted(range(len(sizes)), key=lambda i: (sizes[i], bin(adj[i]).count("1")))
    pos = {v: k for k, v in enumerate(order)}
    new = []
    for v in order:
        m = 0
        for w in range(len(sizes)):
            if adj[v] >> w & 1:
                m |= 1 << pos[w]
        new.append(m)
    return tuple(sizes[v] for v in order), tuple(new)


def drop(sizes, adj, c):
    keep = [v for v in range(len(sizes)) if v != c]
    pos = {v: k for k, v in enumerate(keep)}
    new = []
    for v in keep:
        m = 0
        for w in keep:
            if adj[v] >> w & 1:
                m |= 1 << pos[w]
        new.append(m)
    return canon([sizes[v] for v in keep], new)


def merge(sizes, adj, c, z):
    sizes = list(sizes)
    adj = list(adj)
    sizes[z] += sizes[c]
    for w in range(len(sizes)):
        if adj[c] >> w & 1 and w != z:
            adj[z] |= 1 << w
            adj[w] |= 1 << z
    return drop(sizes, adj, c)


def solver(s, D, R):
    @lru_cache(maxsize=None)
    def V(sizes, adj):
        best = float(sum(sizes))
        for c in range(len(sizes)):
            nb = [z for z in range(len(sizes)) if adj[c] >> z & 1]
            if sizes[c] >= R or len(nb) > D:
                continue
            val = (1 - s * len(nb)) * V(*drop(sizes, adj, c))
            for z in nb:
                val += s * V(*merge(sizes, adj, c, z))
            best = min(best, val)
        return best
    return V


h = 1e-6
count = 0
worst = 0.0
bad = 0
for D in (2, 3, 4):
    for s in (0.04, 0.1, 0.2, 0.25):
        for R in range(2, NMAX + 1):
            V = solver(s, D, R)
            W = solver(s - h, D, R)
            for n in range(2, NMAX + 1):
                pairs = list(itertools.combinations(range(n), 2))
                seen = set()
                for mask in range(1, 1 << len(pairs)):
                    adj = [0] * n
                    for k, (a, b) in enumerate(pairs):
                        if mask >> k & 1:
                            adj[a] |= 1 << b
                            adj[b] |= 1 << a
                    st = canon([1] * n, adj)
                    if st in seen:
                        continue
                    seen.add(st)
                    v = V(*st)
                    left = 0.0
                    for a, b in pairs:
                        if st[1][a] >> b & 1:
                            left += max(0.0, V(*merge(st[0], st[1], a, b)) - v)
                    right = (v - W(*st)) / h
                    count += 1
                    if left > right + 1e-3:
                        bad += 1
                        print("FAILS", D, s, R, st, left, right)
                    elif right > 1e-3:
                        worst = max(worst, left / right)
print("cases", count, "failures", bad, "largest ratio left/right", round(worst, 4))
