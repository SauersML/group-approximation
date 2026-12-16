"""pattern.py CASE SEED : test of the short construction (paper 6).
Builds J (zero set in a join of three circles, starred), times a circle for n = 5, the surfaces F_Pi,
the chambers (delta, sheet, sigma_2 < ... < sigma_n), and checks on random chambers that the moves are
involutions without fixed points and that the links R_T are what the text says.
"""
import itertools, os, random, sys, time
from collections import defaultdict
case = sys.argv[1]
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
T0 = time.time()
LIMIT = float(os.environ.get('LIMIT', 14))

# ---------------------------------------------------------------- cell complexes: dim, facets, vertices
class Cx:
    def __init__(s):
        s.dim, s.fac = {}, {}
    def add(s, c, d, f):
        s.dim[c], s.fac[c] = d, frozenset(f)
    def finish(s):
        s.cof = defaultdict(set)
        for c, f in s.fac.items():
            for g in f: s.cof[g].add(c)
        s.low = {}
        for c in sorted(s.dim, key=s.dim.get):
            r = {c}
            for g in s.fac[c]: r |= s.low[g]
            s.low[c] = frozenset(r)
        s.ver = {c: frozenset(x for x in s.low[c] if s.dim[x] == 0) for c in s.dim}
        s.up = defaultdict(set)
        for c in s.dim:
            for g in s.low[c]: s.up[g].add(c)

def zero_set(sizes):
    """circles with sizes[i] vertices, values 0,+,0,-,..; the cells of {phi = 0}."""
    val, simp = {}, []
    for i, m in enumerate(sizes):
        assert m % 4 == 0
        V = [(i, j) for j in range(m)]
        for j in range(m): val[V[j]] = [0, 1, 0, -1][j % 4]
        simp.append([()] + [(v,) for v in V] + [(V[j], V[(j + 1) % m]) for j in range(m)])
    J = Cx()
    cells = set()
    for a in simp[0]:
        for b in simp[1]:
            for c in simp[2]:
                s = frozenset(a + b + c)
                if s: cells.add(s)
    def cell_dim(s):
        p = sum(val[v] > 0 for v in s); q = sum(val[v] < 0 for v in s)
        if p == q == 0: return len(s) - 1
        if p and q: return len(s) - 2
        return None
    for s in cells:
        d = cell_dim(s)
        if d is None: continue
        f = {s - {v} for v in s if len(s) > 1 and cell_dim(s - {v}) == d - 1}
        z = frozenset(v for v in s if val[v] == 0)
        if z != s and z and len(z) == len(s) - 2: f.add(z)
        J.add(s, d, f)
    J.finish()
    return J

def star(J, r):
    """star subdivision at the cell r"""
    N, x = Cx(), ('x', r)
    gone = J.up[r]
    bd = set()
    for c in gone: bd |= J.low[c]
    bd -= gone
    for c in J.dim:
        if c not in gone: N.add(c, J.dim[c], J.fac[c])
    N.add(x, 0, ())
    for t in bd:
        N.add(('*', r, t), J.dim[t] + 1,
              {t} | ({('*', r, g) for g in J.fac[t]} if J.dim[t] else {x}))
    N.finish()
    return N

def product(J, m):
    """J times a circle with m vertices"""
    N = Cx()
    for c in J.dim:
        for j in range(m):
            N.add((c, 'v', j), J.dim[c], {(g, 'v', j) for g in J.fac[c]})
            N.add((c, 'e', j), J.dim[c] + 1,
                  {(c, 'v', j), (c, 'v', (j + 1) % m)} | {(g, 'e', j) for g in J.fac[c]})
    N.finish()
    return N

# ---------------------------------------------------------------- the cases: sizes of circles, triangles of K
z = lambda i, j: (i, 2 * j)                       # the j-th zero of the circle i
if case in ('octa', 'octa5'):                    # octahedron without two opposite faces: two bad triangles
    sizes = (4, 4, 4)
    tri = [t for t in itertools.product((0, 1), repeat=3) if sum(t) % 3]
elif case == 'one':
    sizes, tri = (4, 4, 4), [(0, 0, 0)]
elif case in ('wheel', 'wheel5'):                # cone on an 8-cycle: bad triangles and bad edges
    sizes = (4, 8, 8)
    tri = [(0, j, j) for j in range(4)] + [(0, j, (j + 1) % 4) for j in range(4)]
K = set()
for t in tri:
    vs = [z(i, t[i]) for i in range(3)]
    for k in (1, 2, 3):
        for u in itertools.combinations(vs, k): K.add(frozenset(u))
KV = {next(iter(s)) for s in K if len(s) == 1}

J = zero_set(sizes)
bad = [c for c in J.dim if isinstance(c, frozenset) and c <= KV and c not in K]
print(case, 'cells', len(J.dim), 'triangles of K', len(tri), 'bad', sorted(len(b) for b in bad))
for b in sorted(bad, key=len, reverse=True): J = star(J, b)
n = 4
color = {frozenset([v]): v[0] for v in KV}
Kc = {s: s for s in K}
if case.endswith('5'):
    J = product(J, 3); n = 5
    color = {(c, 'v', 0): i for c, i in color.items()}
    Kc = {(s, 'v', 0): s for s in K}
D = J.dim
print('J: numbers of cells by dimension', [sum(1 for c in D if D[c] == d) for d in range(n + 1)],
      'Euler', sum((-1) ** D[c] for c in D))
# K is full: every cell meets K in the empty set or in one simplex
for c in D:
    m = [x for x in J.low[c] if x in Kc]
    if m:
        top = [x for x in m if D[x] == max(D[y] for y in m)]
        assert len(top) == 1 and all(x in J.low[top[0]] for x in m), 'not full'
print('K is full in J')
assert all(len(J.cof[c]) == 2 for c in D if D[c] == n - 1)

def orb_count(items, moves):
    seen, k = set(), 0
    for a in items:
        if a in seen: continue
        k += 1; st = [a]; seen.add(a)
        while st:
            b = st.pop()
            for g in moves:
                c = g(b)
                if c not in seen: seen.add(c); st.append(c)
    return k

# ---------------------------------------------------------------- coloured edges and discs
for c in D:
    if D[c] == 0 and c not in color: color[c] = random.randrange(3)
seg = {}                                          # 1-cell -> (first vertex, colours along it)
for e in D:
    if D[e] != 1: continue
    a, b = sorted(J.ver[e], key=repr)
    i, j = color[a], color[b]
    if e in Kc: assert i != j; w = [i, j]
    elif i == j: w = [i, random.choice([k for k in range(3) if k != i]), i]
    else: w = random.choice([[i, j], [i, 3 - i - j, j], [i, j, i, j]])
    seg[e] = (a, w)

def boundary(P):
    """cyclic list of (1-cell, number of the segment) and the word of colours"""
    es = set(J.fac[P]); e = min(es, key=repr); es.discard(e)
    a, w = seg[e]
    out, word = [(e, q) for q in range(len(w) - 1)], w[:-1]
    x = next(v for v in J.ver[e] if v != a)
    while es:
        e = next(f for f in es if x in J.ver[f]); es.discard(e)
        a, w = seg[e]
        q = list(range(len(w) - 1))
        if a == x: out += [(e, k) for k in q]; word = word + w[:-1]
        else: out += [(e, k) for k in q[::-1]]; word = word + w[::-1][:-1]
        x = next(v for v in J.ver[e] if v != x)
    return out, tuple(word)

DISC = {}
def disc(word):
    """3-coloured disc: nb[(t, i)] = t' or ('B', s); at least 8 triangles at each boundary vertex"""
    if word in DISC: return DISC[word]
    nb, cnt, m = {}, itertools.count(), len(word)
    def glue(a, b): nb[a] = b[0]; nb[b] = a[0]
    first, opened = [], []
    for s in range(m):
        t = next(cnt); c, d = word[s], word[(s + 1) % m]
        nb[(t, 3 - c - d)] = ('B', s); first.append(t)
    for s in range(m):                            # fan at the vertex s, between the triangles s-1 and s
        c, p, q = word[s], word[s - 1], word[(s + 1) % m]
        left = (first[s - 1], p)                  # the side from vertex s to z_(s-1): opposite to colour p
        zl, zr = 3 - c - p, 3 - c - q
        k = 5 if zl == zr else 6
        cur = zl
        for _ in range(k + 1):
            t = next(cnt); new = 3 - c - cur
            glue(left, (t, new)); opened.append(((t, c), cur, new)); left = (t, cur); cur = new
        assert cur == zr
        glue(left, (first[s], q))
    B = opened                                    # open sides (side, colour of begin, colour of end)
    while True:
        L = len(B)
        i = next((i for i in range(L) if L > 2 and B[i][1] != B[(i + 1) % L][2]), None)
        if i is None: break
        j = (i + 1) % L
        (a, u, v), (b, _, w) = B[i], B[j]
        t = next(cnt); glue(a, (t, w)); glue(b, (t, u))
        B[i] = ((t, v), u, w); del B[j]
    c = 3 - B[0][1] - B[0][2]
    ts = [next(cnt) for _ in B]
    for k, (a, u, v) in enumerate(B):
        glue(a, (ts[k], c))
        glue((ts[k], u), (ts[(k + 1) % len(B)], u))
    N = next(cnt)
    assert len(nb) == 3 * N
    for (t, i), r in nb.items():
        if not isinstance(r, tuple): assert nb[(r, i)] == t and r != t
    # orientation, vertices, weights
    sg = {0: 1}; st = [0]
    while st:
        t = st.pop()
        for i in range(3):
            r = nb[(t, i)]
            if isinstance(r, tuple): continue
            if r in sg: assert sg[r] == -sg[t]
            else: sg[r] = -sg[t]; st.append(r)
    vert, ring, inner = {}, [], []
    for t in range(N):
        for k in range(3):
            if (t, k) in vert: continue
            r, x, closed = [], t, True
            while True:                           # turn to the left
                r.append(x)
                y = nb[(x, (k + (1 if sg[x] > 0 else 2)) % 3)]
                if isinstance(y, tuple): closed = False; break
                if y == t: break
                x = y
            if not closed:
                x = t
                while True:
                    y = nb[(x, (k + (2 if sg[x] > 0 else 1)) % 3)]
                    if isinstance(y, tuple): break
                    r.append(y); x = y
                assert len(r) >= 8, 'too few triangles at the boundary'
            for x in r: vert[(x, k)] = len(ring)
            if closed: inner.append(len(ring))
            ring.append(r)
    assert len(ring) - (3 * N + m) // 2 + N == 1  # Euler number of a disc
    ins = set(inner); assert len(inner) >= 2
    wt = {v: 1 for v in inner}
    s = (len(inner) - 1) % 5
    if s == 0: wt[inner[0]] = 2; s = 1
    wt[inner[-1]] = (-s) % 5
    assert sum(wt.values()) % 5 == 0 and all(wt.values())
    adj = defaultdict(list)
    for (t, i), r in nb.items():
        if isinstance(r, tuple): continue
        a, b = vert[(t, (i + 1) % 3)], vert[(t, (i + 2) % 3)]
        if a in ins and b in ins: adj[a].append((b, t, i)); adj[b].append((a, t, i))
    order, par = [inner[0]], {inner[0]: None}
    for v in order:
        for b, t, i in adj[v]:
            if b not in par: par[b] = (v, t, i); order.append(b)
    assert len(order) == len(inner), 'inner graph not connected'
    al = defaultdict(int)
    for v in order[::-1]:
        if par[v] is None: assert wt[v] % 5 == 0; break
        p, t, i = par[v]; r = nb[(t, i)]
        k = next(k for k in range(3) if k != i and vert[(t, k)] == v)
        s = wt[v] if (k + (1 if sg[t] > 0 else 2)) % 3 == i else -wt[v]
        al[(t, i)] += s; al[(r, i)] -= s; wt[p] += wt[v]
    for v in inner:                               # all branch points have order 5
        k = next(k for k in range(3) if vert[(ring[v][0], k)] == v)
        tot = sum(al[(x, (k + (1 if sg[x] > 0 else 2)) % 3)] for x in ring[v])
        assert tot % 5, 'unbranched vertex'
        assert 5 * len(ring[v]) >= 8
    DISC[word] = (N, nb, al)
    return DISC[word]

BD, FACE = {}, {}
def surf(P):
    if P not in FACE:
        BD[P], w = boundary(P)
        FACE[P] = (1, {(0, 3 - w[s] - w[(s + 1) % 3]): ('B', s) for s in range(3)}, {}) if P in Kc else disc(w)
        if P in Kc: assert len(w) == 3
    return FACE[P]
POS = {}
def pos(P, x):
    surf(P)
    if P not in POS: POS[P] = {y: s for s, y in enumerate(BD[P])}
    return POS[P][x]
BT = {}
def side(P, s):
    """the triangle of F_P at the boundary segment s, and the colour opposite"""
    if P not in BT:
        BT[P] = {r[1]: a for a, r in surf(P)[1].items() if isinstance(r, tuple)}
    return BT[P][s]

# ---------------------------------------------------------------- chambers (t, m, sigma_2, ..., sigma_n)
def other(lo, hi, c, d):
    r = [x for x in J.cof[lo] if x != c and (hi is None or x in J.fac[hi])]
    assert len(r) == 1, 'not a manifold'
    return r[0]
def move(a, c):
    t, m, F = c
    if a >= 3:
        j = a - 2                                 # F[0] is sigma_2
        lo, hi = F[j - 1], F[j + 1] if j + 1 < len(F) else None
        return (t, m, F[:j] + (other(lo, hi, F[j], a),) + F[j + 1:])
    P = F[0]
    r = surf(P)[1][(t, a)]
    if not isinstance(r, tuple): return (r, (m + surf(P)[2].get((t, a), 0)) % 5, F)
    e, q = BD[P][r[1]]
    R = other(e, F[1], P, 2)
    t2, i = side(R, pos(R, (e, q)))
    assert i == a, 'colours do not fit'
    return (t2, m, (R,) + F[1:])
def rand_chamber(P=None):
    F = [P or random.choice([c for c in D if D[c] == 2])]
    while len(F) < n - 1: F.append(random.choice(sorted(J.cof[F[-1]], key=repr)))
    return (random.randrange(surf(F[0])[0]), random.randrange(5), tuple(F))
def orbit(c, T):
    seen, st = {c}, [c]
    while st:
        b = st.pop()
        for a in T:
            x = move(a, b)
            assert x != b and move(a, x) == b, 'no involution'
            if x not in seen: seen.add(x); st.append(x)
        if len(seen) > 60000: return None
    return seen

def rank2(rows):
    piv, r = {}, 0
    for x in rows:
        while x:
            h = x.bit_length() - 1
            if h in piv: x ^= piv[h]
            else: piv[h] = x; r += 1; break
    return r

def faces(O, T, A):
    """number of each chamber's face with vertex set A = orbit under T - A"""
    lab, k, rest = {}, 0, [a for a in T if a not in A]
    for c in O:
        if c in lab: continue
        st = [c]; lab[c] = k
        while st:
            b = st.pop()
            for a in rest:
                x = move(a, b)
                if x not in lab: lab[x] = k; st.append(x)
        k += 1
    return lab, k

kinds, tested, skipped = defaultdict(int), 0, 0
Kt = [c for c in Kc if D[c] == 2]
want = [None] * (6 if LIMIT < 60 else 60) + Kt
random.shuffle(want)
for P in want:
    if time.time() - T0 > LIMIT: print('time is up'); break
    c = rand_chamber(P)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        if time.time() - T0 > LIMIT: break
        T = (i, j) + tuple(range(3, n + 1))
        O = orbit(c, T)
        if O is None: skipped += 1; continue
        lab = {A: faces(O, T, A) for k in range(1, len(T)) for A in itertools.combinations(T, k)}
        f = [sum(lab[A][1] for A in lab if len(A) == k) for k in range(1, len(T))] + [len(O)]
        chi = sum((-1) ** k * x for k, x in enumerate(f))
        assert chi == (0 if len(T) % 2 == 0 else 2), ('Euler number', f)
        if len(T) == 4:                           # the links of the vertices are 2-spheres
            for a in T:
                cnt = defaultdict(lambda: [set(), set(), 0])
                va = lab[(a,)][0]
                for x in O: cnt[va[x]][2] += 1
                for A in lab:
                    if a in A and len(A) in (2, 3):
                        l = lab[A][0]
                        for x in O: cnt[va[x]][len(A) - 2].add((A, l[x]))
                assert all(len(p) - len(q) + r == 2 for p, q, r in cnt.values()), 'link of a vertex'
        # H_1 mod 2 of R_T
        if f[1] < 5000:
            eid, vid = {}, {}
            for A in lab:
                l = lab[A][0]
                if len(A) == 1:
                    for x in O: vid.setdefault((A, l[x]), len(vid))
                if len(A) == 2:
                    for x in O: eid.setdefault((A, l[x]), len(eid))
            d1, d2 = {}, {}
            for A in lab:
                l = lab[A][0]
                if len(A) == 2:
                    for x in O:
                        d1[(A, l[x])] = sum(1 << vid[((a,), lab[(a,)][0][x])] for a in A)
                if len(A) == 3:
                    for x in O:
                        d2[(A, l[x])] = sum(1 << eid[(B, lab[B][0][x])] for B in itertools.combinations(A, 2))
            h1 = len(eid) - rank2(d1.values()) - rank2(d2.values())
            assert len(vid) - rank2(d1.values()) == 1 and h1 == 0, ('H_1', h1)
            kinds['H_1 = 0'] += 1
        # the {e_i, e_j}-circles: at least 8 triangles, unless all are triangles of K
        for x in random.sample(sorted(O, key=repr), min(40, len(O))):
            y, k, inK = x, 0, True
            while True:
                inK &= y[2][0] in Kc
                y = move(j, move(i, y)); k += 2
                if y == x: break
            assert k >= 8 or inK, 'short circle'
        tested += 1; kinds['chambers in R_T up to %d' % (10 ** len(str(len(O))))] += 1
print('complexes R_T tested', tested, 'too large', skipped, dict(kinds), 'discs', len(DISC),
      'largest disc', max([x[0] for x in DISC.values()] or [0]), 'seconds %.1f' % (time.time() - T0))
