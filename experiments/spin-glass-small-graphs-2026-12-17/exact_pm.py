"""exact_pm.py N : couplings +-J of one strength on every graph with N points, exact for every temperature at once.

u = tanh(beta J) in (0,1), signs independent and fair.  Zhat = sum over even subgraphs, N = sum over subgraphs with odd degree exactly at 0 and 1,
each edge with its sign times u, so <s_0 s_1> = N / Zhat.  Tested, for all graphs on N points with 0 and 1 connected, up to relabelling:
    D(u) = E N^2 / E Zhat^2 - E (N / Zhat)^2  >= 0  on (0,1)       (glass weaker than the ferromagnet with tanh K = u^2)
D times positive denominators is a polynomial P with integer coefficients.  Factors u and 1-u are taken out.  Then the interval is halved until
Descartes' rule (after t -> t/(1+t)) shows no zero in a piece, and the sign is read off.  Integers only, no rounding anywhere.
"""
import itertools
import sys
from collections import Counter
from fractions import Fraction

n = int(sys.argv[1])
E = list(itertools.combinations(range(n), 2))


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return r


def add(a, b, s=1):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += s * x
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r


def shift1(p):                       # p(x + 1)
    p = p[:]
    for i in range(len(p) - 1):
        for j in range(len(p) - 2, i - 1, -1): p[j] += p[j + 1]
    return p


def signs(p):                        # sign changes of (1+t)^deg p(1/(1+t)), t > 0: zeros of p in (0,1) at most
    q = [x for x in shift1(p[::-1]) if x]
    return sum((a > 0) != (b > 0) for a, b in zip(q, q[1:]))


def value(p, x):
    r = Fraction(0)
    for c in reversed(p): r = r * x + c
    return r


def pieces(p, lo, hi, depth=0):
    """p on (0,1) stands for the polynomial on (lo,hi). Returns [(lo, hi, sign or None)]"""
    v = signs(p)
    if v == 0:
        x = value(p, Fraction(1, 2))
        return [(lo, hi, (x > 0) - (x < 0))]
    if depth == 14: return [(lo, hi, None)]
    d, m = len(p) - 1, (lo + hi) / 2
    left = [c << (d - i) for i, c in enumerate(p)]            # 2^d p(x/2)
    x = value(p, Fraction(1, 2))
    return pieces(left, lo, m, depth + 1) + [(m, m, (x > 0) - (x < 0))] + pieces(shift1(left), m, hi, depth + 1)


def test(g):
    ed = [e for i, e in enumerate(E) if g >> i & 1]
    k, par, tree = len(ed), list(range(n)), 0
    ev, od = [], []
    for s in range(1 << k):
        deg = 0
        for i in range(k):
            if s >> i & 1: deg ^= (1 << ed[i][0]) ^ (1 << ed[i][1])
        if deg == 0: ev.append(s)
        elif deg == 3: od.append(s)

    def f(x):
        while par[x] != x: x = par[x]
        return x
    for i, (a, b) in enumerate(ed):
        if f(a) != f(b): par[f(a)] = f(b); tree |= 1 << i
    free = [i for i in range(k) if not tree >> i & 1]
    cl = Counter()
    for c in range(1 << len(free)):
        neg = sum(1 << free[i] for i in range(len(free)) if c >> i & 1)
        Z, N = [0] * (k + 1), [0] * (k + 1)
        for s in ev: Z[bin(s).count("1")] += (-1) ** bin(s & neg).count("1")
        for s in od: N[bin(s).count("1")] += (-1) ** bin(s & neg).count("1")
        cl[tuple(Z), max(tuple(N), tuple(-x for x in N))] += 1
    M = 1 << len(free)
    A, B = [0] * (2 * k + 1), [0] * (2 * k + 1)
    for s in od: A[2 * bin(s).count("1")] += 1
    for s in ev: B[2 * bin(s).count("1")] += 1
    byZ = {}
    for (Z, N), m in cl.items():
        byZ[Z] = add(byZ.get(Z, [0]), [m * x for x in mul(N, N)])
    Zs = list(byZ)
    full = [M]
    for Z in Zs: full = mul(full, mul(Z, Z))
    P = mul(A, full)
    for Z in Zs:
        r = mul(B, byZ[Z])
        for W in Zs:
            if W != Z: r = mul(r, mul(W, W))
        P = add(P, r, -1)
    test.last = P, mul(B, full)        # D = first / second
    if P == [0]: return ed, "equal", len(Zs)
    while P[0] == 0: P = P[1:]
    while sum(P) == 0:                 # divide by (1 - u)
        q, r = [], 0
        for c in P[:-1]: r += c; q.append(r)
        P = q
    ps = pieces(P, Fraction(0), Fraction(1))
    neg = [(float(a), float(b)) for a, b, s in ps if s == -1]
    unk = [(float(a), float(b)) for a, b, s in ps if not s]
    test.most = max(getattr(test, "most", 0), len(ps))
    return ed, "VIOLATED on " + str(neg) if neg else "undecided on " + str(unk) if unk else "strict", len(Zs)


if len(sys.argv) > 2: raise SystemExit      # only the functions are wanted (brute_check.py)
seen, count = set(), Counter()
idx = {e: i for i, e in enumerate(E)}
perms = [p + q for p in ((0, 1), (1, 0)) for q in itertools.permutations(range(2, n))]
maps = [[idx[tuple(sorted((p[a], p[b])))] for a, b in E] for p in perms]
for g in range(1, 1 << len(E)):
    c = min(sum(1 << m[i] for i in range(len(E)) if g >> i & 1) for m in maps)
    if c in seen: continue
    seen.add(c)
    comp, new = {0}, True
    while new:
        new = False
        for i, (a, b) in enumerate(E):
            if g >> i & 1 and (a in comp) != (b in comp): comp |= {a, b}; new = True
    if 1 not in comp: continue
    ed, what, z = test(g)
    count[what.split(" on ")[0]] += 1
    if what not in ("strict", "equal"): print(what, ed, flush=True)
print("points", n, "graphs with two marked connected points:", sum(count.values()), dict(count), "most pieces:", getattr(test, "most", 0))
