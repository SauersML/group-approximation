"""exact6.py N STATE SECONDS : same question as exact_pm.py (couplings +-J, one strength, all temperatures at once), fast enough for 6 points.

Only graphs on exactly N points that become 2-connected when the edge 01 is added.  In all others <s_0 s_1> is a product over smaller graphs (or
points hang off that do not matter), and the inequality is a product of smaller ones.
With u = 1/(1+t), t > 0, every polynomial of degree at most D in u is multiplied by (1+t)^D.  If the numerator of  E N^2/E Z^2 - E N^2/Z^2  has only
coefficients >= 0 in t, the inequality is proved for this graph; "NEGATIVE" means only that some coefficient is < 0 and has to be looked at.
Polynomials are single large integers (value at t = 2^b, b large enough for every coefficient).  Finished graphs go to STATE, one line each;
a restart goes on after them.  Stops by itself after SECONDS.
"""
import itertools
import os
import resource
import sys
import time
from collections import Counter

n, state, limit = int(sys.argv[1]), sys.argv[2], float(sys.argv[3])
t0 = time.time()
E = list(itertools.combinations(range(n), 2))


def connected(ed, pts):
    pts = set(pts)
    comp, new = {min(pts)}, True
    while new:
        new = False
        for a, b in ed:
            if a in pts and b in pts and (a in comp) != (b in comp): comp |= {a, b}; new = True
    return comp == pts


def wht(v):
    v, h = v[:], 1
    while h < len(v):
        for i in range(0, len(v), 2 * h):
            for j in range(i, i + h): v[j], v[j + h] = v[j] + v[j + h], v[j] - v[j + h]
        h *= 2
    return v


def tree_sum(L):
    """sum of num/den over the list, as one fraction"""
    while len(L) > 1:
        L = [(L[i][0] * L[i + 1][1] + L[i + 1][0] * L[i][1], L[i][1] * L[i + 1][1]) if i + 1 < len(L) else L[i] for i in range(0, len(L), 2)]
    return L[0]


def test(ed):
    k, par, tree = len(ed), {i: (i, 0) for i in range(n)}, []
    # spanning tree by search from 0; path[x] = edge set of the tree path from 0 to x
    path, new = {0: 0}, True
    while new:
        new = False
        for i, (a, b) in enumerate(ed):
            if (a in path) != (b in path):
                if a in path: path[b] = path[a] | 1 << i
                else: path[a] = path[b] | 1 << i
                tree.append(i)
                new = True
    free = [i for i in range(k) if i not in tree]
    loop = [path[ed[i][0]] ^ path[ed[i][1]] ^ 1 << i for i in free]
    M = 1 << len(free)
    ev = [0] * M
    for c in range(1, M):
        low = (c & -c).bit_length() - 1
        ev[c] = ev[c & c - 1] ^ loop[low]
    cnt = lambda s: bin(s).count("1")
    ze, no = [[0] * M for _ in range(k + 1)], [[0] * M for _ in range(k + 1)]
    for c in range(M):
        ze[cnt(ev[c])][c] += 1
        no[cnt(ev[c] ^ path[1])][c] += 1
    A, B = [sum(r) for r in no], [sum(r) for r in ze]                # in tau = u^2
    ze, no = [wht(r) for r in ze], [wht(r) for r in no]
    cl = Counter()
    for c in range(M):
        N = tuple(r[c] for r in no)
        cl[tuple(r[c] for r in ze), max(N, tuple(-x for x in N))] += 1
    Zs = {z for z, _ in cl}
    size = lambda p, D: sum(abs(x) << D - i for i, x in enumerate(p))
    bound = M * size([x for a in A for x in (a, 0)], 2 * k + 1)
    for z in Zs: bound *= size(z, k) ** 2
    b = 2 * bound.bit_length() // 1 // 2 + 3 + size([x for a in B for x in (a, 0)], 2 * k + 1).bit_length()
    p1 = [1]
    for _ in range(2 * k): p1.append(p1[-1] * ((1 << b) + 1))
    at = lambda p, D, s=1: sum(x * p1[D - s * i] for i, x in enumerate(p) if x)
    num = Counter()
    for (z, N), m in cl.items(): num[z] += m * at(N, k) ** 2
    top, den = tree_sum([(num[z], at(z, k) ** 2) for z in Zs])
    P = M * at(A, 2 * k, 2) * den - at(B, 2 * k, 2) * top
    if P == 0: return "equal", len(Zs), 0
    # signs of the coefficients: P = sum c_i 2^(b i), |c_i| < 2^(b-1)
    if P < 0: return "NEGATIVE", len(Zs), -1
    deg, half = P.bit_length() // b + 1, 1 << b - 1
    raw = (P + half * (((1 << b * (deg + 1)) - 1) // ((1 << b) - 1))).to_bytes((b * (deg + 2)) // 8 + 1, "little")
    neg = 0
    for i in range(deg + 1):
        lo = b * (i + 1) - 1                                          # top bit of digit i: 1 exactly if c_i >= 0
        neg += not raw[lo >> 3] >> (lo & 7) & 1
    return ("NEGATIVE" if neg else "strict"), len(Zs), neg


idx = {e: i for i, e in enumerate(E)}
perms = [p + q for p in ((0, 1), (1, 0)) for q in itertools.permutations(range(2, n))]
maps = [[1 << idx[tuple(sorted((p[a], p[b])))] for a, b in E] for p in perms]
todo, seen = [], bytearray(1 << len(E))
for g in range(1, 1 << len(E)):
    if seen[g]: continue
    bits = [i for i in range(len(E)) if g >> i & 1]
    for m in maps: seen[sum(m[i] for i in bits)] = 1
    ed = [E[i] for i in bits]
    ed1 = set(ed) | {(0, 1)}
    if all(connected(ed1, [x for x in range(n) if x != y]) for y in range(n)) and connected(ed, range(n)): todo.append((len(ed), g, ed))
todo.sort()
done = {}
if os.path.exists(state):
    for line in open(state):
        w = line.split()
        if len(w) >= 4: done[int(w[0])] = w[1:]
print(len(todo), "graphs,", len(done), "done before,", "%.1f s for the list" % (time.time() - t0), flush=True)
last, seconds = 0, Counter()
with open(state, "a") as out:
    for k, g, ed in todo:
        if g in done: continue
        if time.time() - t0 + 2 * last > limit: print("time is up, next has", k, "edges"); break
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 7e8 * (1 if sys.platform == "darwin" else 1 / 1024): print("memory stop, next has", k, "edges"); break
        t = time.time()
        what, z, neg = test(ed)
        last = time.time() - t
        seconds[k] += last
        done[g] = [what, str(k), str(z), str(neg)]
        print(g, what, k, z, neg, "%.2f" % last, file=out, flush=True)
        if what == "NEGATIVE": print("NEGATIVE", ed, neg, flush=True)
print("finished", len(done), "of", len(todo), dict(Counter(w[0] for w in done.values())), "seconds by edges:", {k: round(s, 1) for k, s in seconds.items()})
