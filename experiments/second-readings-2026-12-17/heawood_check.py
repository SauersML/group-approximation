"""Own check, written from the statement on the claim page only.
Reads the 22 monomial matrices from origin/main, checks every relation with exact integer arithmetic.
A matrix M sends e_i to z^c[i] e_{p[i]}, z = exp(2 pi i/3)."""
import gzip, json, subprocess
from array import array
G = "."  # run it inside a clone of this repository
F = "experiments/odd-p-incidence-pquotient-2026-09-17/heawood_p3_monomial.json.gz"
raw = subprocess.run(["git", "-C", G, "show", "origin/main:" + F], capture_output=True).stdout
d = json.loads(gzip.decompress(raw))
print("keys:", {k: (type(v).__name__, len(v) if hasattr(v, "__len__") else v) for k, v in d.items()} if isinstance(d, dict) else (type(d), len(d)))
def find(d):
    """accept lists of (perm, phase) in any of the obvious layouts"""
    ms = d.get("matrices") or d.get("gens") or d.get("X") if isinstance(d, dict) else d
    return ms
ms = find(d)
if ms is None:
    print(str(d)[:600]); raise SystemExit
print(len(ms), type(ms[0]), str(ms[0])[:150])
M = []
for m in ms:
    if isinstance(m, dict):
        p = m.get("perm") or m.get("pi"); c = m.get("phase") or m.get("phases") or m.get("c")
    else:
        p, c = m
    M.append((p, c))
n = len(M[0][0])
if min(M[0][0]) == 1:
    M = [([x - 1 for x in p], c) for p, c in M]
for p, c in M:
    assert len(p) == len(c) == n and sorted(p) == list(range(n)) and all(0 <= x < 3 for x in c)
print("size", n, "= 3^8:", n == 3 ** 8, "; matrices:", len(M))
def mul(a, b):            # a*b : first b, then a
    pa, ca = a; pb, cb = b
    return [pa[pb[i]] for i in range(n)], [(cb[i] + ca[pb[i]]) % 3 for i in range(n)]
def inv(a):
    p, c = a; q = [0] * n; e = [0] * n
    for i in range(n): q[p[i]] = i; e[p[i]] = -c[i] % 3
    return q, e
def scalar(a):
    p, c = a
    return c[0] if all(p[i] == i and c[i] == c[0] for i in range(n)) else None
# the graph: vertices 0..13, for even i the edges i -> i+1 and i -> i+5
edges = [(i, i + 1) for i in range(0, 14, 2)] + [(i, (i + 5) % 14) for i in range(0, 14, 2)]
edges2 = [e for i in range(0, 14, 2) for e in ((i, (i + 1) % 14), (i, (i + 5) % 14))]
# "edges {i,i+1} for all i and {i,i+5} for even i": the cubic graph with 21 edges
E1 = [(i, (i + 1) % 14) for i in range(14)] + [(i, (i + 5) % 14) for i in range(0, 14, 2)]
if isinstance(d, dict) and "edges" in d:
    print("edges in the file:", d["edges"]); E = [tuple(e) for e in d["edges"]]
else:
    E = E1
print("edges used:", len(E), E)
# is it the Heawood graph: cubic, 14 vertices, bipartite, girth 6 (unique (3,6)-cage)
adj = {v: set() for v in range(14)}
for a, b in E: adj[a].add(b); adj[b].add(a)
assert len(E) == 21 and all(len(adj[v]) == 3 for v in adj)
def girth():
    best = 99
    for s in adj:
        dist = {s: 0}; par = {s: None}; q = [s]
        for u in q:
            for w in adj[u]:
                if w not in dist: dist[w] = dist[u] + 1; par[w] = u; q.append(w)
                elif par[u] != w: best = min(best, dist[u] + dist[w] + 1)
    return best
print("girth", girth(), "connected cubic on 14 vertices -> Heawood graph (the only (3,6)-cage)")
def test(E, X, J):
    j = scalar(J)
    if j in (None, 0): return "J is no scalar of order 3"
    for k, x in enumerate(X):
        if scalar(mul(x, mul(x, x))) != 0: return "X%d^3 != 1" % k
    cnt = 0
    for a in range(21):
        for b in range(a):
            if set(E[a]) & set(E[b]):
                cnt += 1
                if mul(X[a], X[b]) != mul(X[b], X[a]): return "edges %s %s do not commute" % (E[a], E[b])
    vals = []
    for v in range(14):
        P = (list(range(n)), [0] * n)
        for k, (t, h) in enumerate(E):
            if h == v: P = mul(P, X[k])
            if t == v: P = mul(P, inv(X[k]))
        vals.append(scalar(P))
    return "J = z^%d, commuting pairs checked %d, vertex products z^%s" % (j, cnt, vals)
X, J = M[:21], M[21]
print("result:", test(E, X, J))
# control: spoil one phase
p, c = X[0]; c2 = list(c); c2[0] = (c2[0] + 1) % 3
print("control with one phase changed:", test(E, [(p, c2)] + X[1:], J))
