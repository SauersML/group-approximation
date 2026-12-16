"""Test of prediction 4: hexagons a1 b1 .. with corners among the 87 points of
F_3 given by words of length <= 3.  Meeting points are computed as
intersections of maximal rank 2 subgroups (pullback of folded graphs).
Whether three elements lie on one line: rank of the Fox matrix at random
matrices mod p.  A rank above 2n proves that they do not."""
import itertools, random, sys, time
src = open('lines65.py').read().split("P = []")[0]
sys.argv = ['x', '3']
exec(src)
T0 = time.time()
BUDGET = 17
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
P = []
for n in range(1, 4):
    for w in words(n):
        if w < inv(w) and not is_power(w):
            P.append(w)
line, graphs, pts = {}, [], []
for i, j in itertools.combinations(range(len(P)), 2):
    if (i, j) in line:
        continue
    Q = [h for h in quotients(graph([P[i], P[j]])) if rank(h) == 2]
    G = {h: gens(h) for h in Q}
    t = [h for h in Q if all(all(contains(h, w) for w in G[k])
                             for k in Q)][0]
    s = [k for k, w in enumerate(P) if contains(t, w)]
    for a, b in itertools.combinations(s, 2):
        line[(a, b)] = len(graphs)
    graphs.append(t)
    pts.append(s)
DEL = []
for E, n in graphs:
    d = {}
    for u, l, v in E:
        d[(u, l)] = v
        d[(v, -l)] = u
    DEL.append(d)
print('lines %d  time %.1f' % (len(graphs), time.time() - T0))


def ln(a, b):
    return line[(a, b) if a < b else (b, a)]


MEET = {}


def meet(x, y):
    """generator of the intersection of lines x, y, or None"""
    if x > y:
        x, y = y, x
    if (x, y) in MEET:
        return MEET[(x, y)]
    d, e = DEL[x], DEL[y]
    adj, q = {(0, 0): None}, [(0, 0)]
    res = None
    for s in q:
        for l in L:
            u, v = d.get((s[0], l)), e.get((s[1], l))
            if u is None or v is None:
                continue
            if adj[s] is not None and l == -adj[s][1]:
                continue
            t = (u, v)
            if t in adj:
                # one cycle: word = path(s) l path(t)^-1
                def path(z):
                    o = []
                    while adj[z] is not None:
                        o.append(adj[z][1])
                        z = adj[z][0]
                    return tuple(reversed(o))
                w = mul(mul(path(s), (l,)), inv(path(t)))
                if w:
                    res = w
                    break
            else:
                adj[t] = (s, l)
                q.append(t)
        if res:
            break
    MEET[(x, y)] = res
    return res


PR = 1000003
N = 3


def rmat():
    return [[random.randrange(PR) for _ in range(N)] for _ in range(N)]


def mm(a, b):
    return [[sum(x * y for x, y in zip(r, c)) % PR for c in zip(*b)]
            for r in a]


def minv(a):
    m = [r[:] + [int(i == j) for j in range(N)] for i, r in enumerate(a)]
    for c in range(N):
        p = next(i for i in range(c, N) if m[i][c])
        m[c], m[p] = m[p], m[c]
        iv = pow(m[c][c], -1, PR)
        m[c] = [x * iv % PR for x in m[c]]
        for i in range(N):
            if i != c and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % PR for x, y in zip(m[i], m[c])]
    return [r[N:] for r in m]


MAT = {}
for g in (1, 2, 3):
    MAT[g] = rmat()
    MAT[-g] = minv(MAT[g])
ID = [[int(i == j) for j in range(N)] for i in range(N)]


def fox(w):
    out = [[[0] * N for _ in range(N)] for _ in range(3)]
    pre = ID
    for l in w:
        nx = mm(pre, MAT[l])
        A, sg = (pre, 1) if l > 0 else (nx, -1)
        o = out[abs(l) - 1]
        for i in range(N):
            for j in range(N):
                o[i][j] = (o[i][j] + sg * A[i][j]) % PR
        pre = nx
    return [sum((out[g][i] for g in range(3)), []) for i in range(N)]


FC = {}


def frank(ws):
    rows = []
    for w in ws:
        if w not in FC:
            FC[w] = fox(w)
        rows += [r[:] for r in FC[w]]
    r = 0
    for c in range(3 * N):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        iv = pow(rows[r][c], -1, PR)
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] * iv % PR
                rows[i] = [(x - f * y) % PR
                           for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def nm(w):
    return ''.join('xyz'[abs(l) - 1] if l > 0 else 'XYZ'[abs(l) - 1]
                   for l in w)


big = [k for k in range(len(pts)) if len(pts[k]) >= 3]
pairs = list(itertools.combinations(big, 2))
random.shuffle(pairs)
print('lines with 3 or more points', len(big), 'pairs', len(pairs))
hexs = hold = distinct = 0
bad = []
used = 0
for X, Y in pairs:
    if time.time() - T0 > BUDGET:
        break
    used += 1
    A = [k for k in pts[X] if k not in pts[Y]]
    B = [k for k in pts[Y] if k not in pts[X]]
    ok = {}
    for a, a2 in itertools.combinations(A, 2):
        for b, b2 in itertools.permutations(B, 2):
            c = meet(ln(a, b2), ln(a2, b))
            if c:
                ok[(a, a2, b, b2)] = c
    for (a, a2, b, b2), c in ok.items():
        for a3 in A:
            if a3 <= a2:
                continue
            for b3 in B:
                if b3 == b or b3 == b2:
                    continue
                d = ok.get((a, a3, b, b3))
                e = ok.get((a2, a3, b2, b3))
                if d and e:
                    hexs += 1
                    if frank([c, d, e]) <= 2 * N:
                        hold += 1
                    else:
                        bad.append([nm(P[k]) for k in (a, a2, a3, b, b2, b3)]
                                   + [nm(c), nm(d), nm(e)])
print('pairs of lines used %d, hexagons with three meeting points %d, '
      'Pappus holds %d, fails %d' % (used, hexs, hold, len(bad)))
bad.sort(key=lambda v: sum(map(len, v)))
for v in bad[:12]:
    print(v)
print('time %.1f' % (time.time() - T0))
