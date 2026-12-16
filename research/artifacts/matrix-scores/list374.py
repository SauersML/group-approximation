"""The list of 374 elements of 2V: checks that the 373 unknowns of the 409 equations without a sign in system-b.txt are
different elements of 2V with square 1, and that in each equation the product of any two unknowns is the third.
Reads only system-b.txt; own exact arithmetic.  Usage: python3 list374.py [path of system-b.txt]"""
import os, re, sys
F = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../experiments/brin-2v-linear-system-2026-12-16/system-b.txt')
names, eqs = {}, []
for line in open(F):
    if line.startswith('v '):
        _, n, w = line.rstrip('\n').split(' ', 2); names[int(n)] = w
    elif line.startswith('e '):
        t = line.split(); eqs.append((int(t[1]), tuple(map(int, t[2:]))))
K = 3                                   # points: cell and the first K letters in both directions
W = [format(i, '0%db' % K) for i in range(2 ** K)]
PTS = [(c, u, v) for c in '123456' for u in W for v in W]
IX = {p: i for i, p in enumerate(PTS)}
def brick(s):
    return s[0], ''.join('01'['LR'.index(c)] for c in s[1:] if c in 'LR'), ''.join('01'['BT'.index(c)] for c in s[1:] if c in 'BT')
def swap(a, b):
    """(a b) as a map of points; both bricks have the same shape after padding, so K letters suffice if lengths agree"""
    a, b = brick(a), brick(b); m = {}
    for p in PTS:
        q = (p[0], p[1], p[2])
        for x, y in ((a, b), (b, a)):
            if p[0] == x[0] and p[1].startswith(x[1]) and p[2].startswith(x[2]):
                q = (y[0], y[1] + p[1][len(x[1]):], y[2] + p[2][len(x[2]):])
        m[p] = q
    return m
# elements as maps from fine bricks to bricks (prefix lengths may change), composed exactly
def comp(f, g):                         # first f, then g; refine when needed
    h = {}
    for p, (c, u, v) in f.items():
        # g is known on bricks of size K x K; image brick (c,u,v) may be larger: then g must act on it as one piece
        cand = [(q, r) for q, r in g.items() if q[0] == c and q[1].startswith(u[:K]) and q[2].startswith(v[:K])] if len(u) < K or len(v) < K else [((c, u[:K], v[:K]), g[(c, u[:K], v[:K])])]
        res = set()
        for q, r in cand:
            du, dv = q[1][len(u):] if len(u) < K else '', q[2][len(v):] if len(v) < K else ''
            eu, ev = u[K:], v[K:]
            assert r[1].endswith(du) and r[2].endswith(dv)
            res.add((r[0], r[1][:len(r[1]) - len(du)] + eu, r[2][:len(r[2]) - len(dv)] + ev))
        assert len(res) == 1, (p, res)
        h[p] = res.pop()
    return h
ONE = {p: p for p in PTS}
cache = {}
defs = {}
signed = [e for e in eqs if e[0] == 1]; assert len(signed) == 1 and eqs[-1] == signed[0]
hom = eqs[:-5]; magic = eqs[-5:]
def el(n):
    if n in cache: return cache[n]
    w = names[n]
    if w.startswith('('):
        f = ONE
        for a, b in re.findall(r'\((\w+) (\w+)\)', w): f = comp(f, swap(a, b))
        cache[n] = f; return f
    raise KeyError(w)
for _ in range(6):                      # r1..r5 are defined by their equations
    for b, (x, y, z) in hom:
        try: el(z)
        except KeyError:
            try: cache[z] = comp(el(x), el(y))
            except KeyError: pass
hv = sorted({v for _, e in hom for v in e})
key = lambda f: tuple(f[p] for p in PTS)
one = key(ONE)
for b, (x, y, z) in hom:
    assert b == 0
    for i, j, k in ((x, y, z), (y, x, z), (y, z, x), (z, y, x), (x, z, y), (z, x, y)):
        assert key(comp(el(i), el(j))) == key(el(k)), (names[x], names[y], names[z])
for v in hv: assert key(comp(el(v), el(v))) == one and key(el(v)) != one
dist = {key(el(v)) for v in hv}
print('equations', len(eqs), 'without sign', len(hom), 'unknowns there', len(hv), 'different elements', len(dist), 'with 1:', len(dist | {one}))
print('lengths', {len(e) for _, e in eqs}, 'magic:', [(b, [names[v] for v in e]) for b, e in magic])
same = {}
for v in hv: same.setdefault(key(el(v)), []).append(names[v])
print('same element:', [s for s in same.values() if len(s) > 1])
