# Independent check of the ghost process lemma (merging at bounded rates), exact fractions, all graphs with at most 5 vertices.
# State: frozenset of heads (cluster frozenset), edges as frozenset of pairs of heads, set of 'top' heads. V(s) = min over policies of E[Y].
from fractions import Fraction as F
from itertools import combinations
import sys, time
sys.setrecursionlimit(10000)

def merge(st, c, z):                       # head c goes into head z
    H, E, T = st; n = c | z; sub = lambda h: n if h in (c, z) else h
    E2 = frozenset(frozenset((sub(a), sub(b))) for a, b in map(tuple, E) if sub(a) != sub(b))
    return (frozenset(map(sub, H)), E2, frozenset(map(sub, T)))
def kill(st, c):
    H, E, T = st; return (H - {c}, frozenset(e for e in E if c not in e), T - {c})
def nb(st, c): return [next(iter(e - {c})) for e in st[1] if c in e]
class Game:
    def __init__(g, s, D, R): g.s, g.D, g.R, g.m = s, D, R, {}
    def locked(g, st, c): return len(c) >= g.R or c in st[2]
    def val(g, st):                        # (V, derivative of the optimal policy's polynomial at s; smallest one over optimal picks)
        if st in g.m: return g.m[st]
        best = [(F(sum(map(len, st[0]))), F(0))]
        for c in st[0]:
            if g.locked(st, c): continue
            N = nb(st, c)
            if len(N) > g.D: continue
            v0, d0 = g.val(kill(st, c)); v = (1 - g.s * len(N)) * v0; d = (1 - g.s * len(N)) * d0
            for z in N: v1, d1 = g.val(merge(st, c, z)); v += g.s * v1; d += v1 - v0 + g.s * d1
            best.append((v, d))
        m = min(b[0] for b in best); g.m[st] = r = (m, min(b[1] for b in best if b[0] == m)); return r

def graphs(n):
    P = list(combinations(range(n), 2)); seen = set()
    from itertools import permutations
    for k in range(1 << len(P)):
        e = frozenset(p for i, p in enumerate(P) if k >> i & 1)
        if e in seen: continue
        for q in permutations(range(n)): seen.add(frozenset(tuple(sorted((q[a], q[b]))) for a, b in e))
        yield e
tests = bad = badlock = 0; tight = F(0); t0 = time.time()
for n in range(2, 6):
    for e in graphs(n):
        h = [frozenset((i,)) for i in range(n)]; E = frozenset(frozenset((h[a], h[b])) for a, b in e)
        for R in range(2, n + 1):
            for D in (2, 3, 4):
                for num in (3, 6, 9):
                    s = F(num, 10 * D) + F(1, 1009); g = Game(s, D, R)
                    for T in [()] + [(i,) for i in range(n)] + ([(0, 1), (1, 2)] if n > 2 else []):
                        st = (frozenset(h), E, frozenset(h[i] for i in T)); v, d = g.val(st); tot = F(0)
                        for a, b in combinations(h, 2):
                            la, lb = g.locked(st, a), g.locked(st, b); w = g.val(merge(st, a, b))[0]
                            if la and lb: badlock += w > v
                            elif frozenset((a, b)) in E: tot += max(w - v, 0)
                        tests += 1; bad += tot > d
                        if d: tight = max(tight, tot / d)
    print('n', n, 'tests', tests, 'lemma 2 fails', bad, 'locked pairs fail', badlock, 'largest quotient', float(tight), 'sec', round(time.time() - t0), flush=True)

# Proposition 3: the real process with rate 1 per adjacent pair, by its forward equation, against V(s0), t slightly below s0
def real(st, R, t, steps=400):
    law = {st: 1.0}; dt = t / steps
    def drift(L):
        out = {}
        for x, p in L.items():
            for e in x[1]:
                a, b = tuple(e); y = merge(x, a, b); out[y] = out.get(y, 0) + p; out[x] = out.get(x, 0) - p
        return out
    def add(L, k, c):
        M = dict(L)
        for x, p in k.items(): M[x] = M.get(x, 0) + c * p
        return M
    for _ in range(steps):
        k1 = drift(law); k2 = drift(add(law, k1, dt / 2)); k3 = drift(add(law, k2, dt / 2)); k4 = drift(add(law, k3, dt))
        for k, c in ((k1, 1), (k2, 2), (k3, 2), (k4, 1)): law = add(law, k, c * dt / 6)
    return sum(p * sum(len(c) for c in x[0] if len(c) >= R) for x, p in law.items())
worst = 0; cnt = zero = badzero = 0
for n in range(2, 6):
    for e in graphs(n):
        if len(e) == 0: continue
        h = [frozenset((i,)) for i in range(n)]; st = (frozenset(h), frozenset(frozenset((h[a], h[b])) for a, b in e), frozenset())
        for R in (2, n):
            for D in (2, 4):
                s = F(1, D) - F(1, 1009); v = float(Game(s, D, R).val(st)[0]); r = real(st, R, float(s), 60); cnt += 1
                if v == 0: zero += 1; badzero += r > 0
                else: worst = max(worst, r / v)
print('Proposition 3: cases', cnt, 'bound 0 in', zero, 'of them, real value not 0 in', badzero, 'largest (real process)/(bound) =', worst, '(must be at most 1)')
