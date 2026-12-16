"""Test of predictions 6 and 7: figures of four lines with six meeting points,
figures of Desargues, and quadrangles with three diagonal points, among the
points of F_3 given by words of length <= N.  Only foldings are used."""
import collections, itertools, random, sys, time
src = open('lines65.py').read().split("P = []")[0]
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
EXTRA = int(sys.argv[3]) if len(sys.argv) > 3 else 0
sys.argv = ['x', str(N)]
exec(src)
T0 = time.time()
random.seed(SEED)
P = [w for n in range(1, N + 1) for w in words(n)
     if w < inv(w) and not is_power(w)]
if EXTRA:
    W4 = [w for w in words(4) if w < inv(w) and not is_power(w)]
    P += random.sample(W4, EXTRA)
line, pts, graphs = {}, [], []
for i, j in itertools.combinations(range(len(P)), 2):
    if (i, j) in line:
        continue
    Q = [h for h in quotients(graph([P[i], P[j]])) if rank(h) == 2]
    G = {h: gens(h) for h in Q}
    t = [h for h in Q if all(all(contains(h, w) for w in G[k])
                             for k in Q)][0]
    s = [k for k, w in enumerate(P) if contains(t, w)]
    for a, b in itertools.combinations(s, 2):
        line[a, b] = line[b, a] = len(pts)
    pts.append(s)
    graphs.append(t)
print('points %d lines %d time %.1f' % (len(P), len(pts), time.time() - T0))
S = [frozenset(s) for s in pts]


def nm(w):
    return ''.join('xyz'[l - 1] if l > 0 else 'XYZ'[-l - 1] for l in w)


def pw(w, k):
    o = ()
    for _ in range(abs(k)):
        o = mul(o, w if k > 0 else inv(w))
    return o


EX = [s * k for k in range(1, 7) for s in (1, -1)]
PW = {(i, k): pw(P[i], k) for i in range(len(P)) for k in EX}


def same(w, i):
    return w != () and mul(w, P[i]) == mul(P[i], w)


def typ_a(p, n):
    """p[i,j] point; elements 1, h1, .., hn-1 with quotients in the points"""
    def go(i, h):
        if i == n:
            return True
        for k in EX:
            g = PW[p[0, i], k]
            if all(same(mul(inv(h[j]), g), p[j + 1, i])
                   for j in range(len(h))):
                if go(i + 1, h + [g]):
                    return True
        return False
    return go(1, [])


def typ_b(p, n):
    def q(i, j):
        return p[(i, j) if i < j else (j, i)]
    for v in range(n):
        o = [i for i in range(n) if i != v]
        if all(any(mul(mul(inv(PW[q(i, j), k]), P[q(v, i)]), PW[q(i, j), k])
                   in (P[q(v, j)], inv(P[q(v, j)])) for k in EX)
               for i, j in itertools.combinations(o, 2)):
            return True
    return False


def kind(p, n):
    return 'a' if typ_a(p, n) else 'b' if typ_b(p, n) else 'other'


# figures of four lines
quads, cnt, other = {}, collections.Counter(), []
tri = [t for t in itertools.combinations(range(len(P)), 3)
       if line[t[0], t[1]] != line[t[0], t[2]]
       and all(len(pts[line[a, b]]) > 2
               for a, b in itertools.combinations(t, 2))]
random.shuffle(tri)
used = 0
for a, b, c in tri:
    if time.time() - T0 > 7.5:
        break
    used += 1
    A, B, C = line[a, b], line[a, c], line[b, c]
    for d in pts[A]:
        if d in (a, b):
            continue
        for e in pts[B]:
            if e in (a, c):
                continue
            l = line[d, e]
            if l in (A, B, C):
                continue
            m = S[l] & S[C]
            if not m:
                continue
            f, = m
            if f in (b, c, d, e):
                continue
            key = frozenset((A, B, C, l))
            if key in quads:
                continue
            p = {(0, 1): a, (0, 2): b, (0, 3): c, (1, 2): d, (1, 3): e,
                 (2, 3): f}
            k = kind(p, 4)
            quads[key] = (p, k)
            cnt[k] += 1
            if k == 'other':
                other.append(p)
print('triangles used %d of %d; figures of four lines: %s; time %.1f'
      % (used, len(tri), dict(cnt), time.time() - T0))
other.sort(key=lambda p: sum(len(P[i]) for i in p.values()))
for p in other[:10]:
    print('  other:', {''.join(map(str, k)): nm(P[i]) for k, i in p.items()})

# figures of Desargues
des, dc, dother = set(), collections.Counter(), []
qs = list(quads.values())
random.shuffle(qs)
for p, k4 in qs:
    if time.time() - T0 > 8.3:
        break
    old = set(p.values())
    for g in range(len(P)):
        if g in old:
            continue
        L1, L2, L3 = (line[p[0, i], g] for i in (1, 2, 3))
        if len({L1, L2, L3}) < 3:
            continue
        for h in pts[L1]:
            if h in old or h == g:
                continue
            m2 = S[L2] & S[line[p[1, 2], h]]
            m3 = S[L3] & S[line[p[1, 3], h]]
            if len(m2) != 1 or len(m3) != 1:
                continue
            u, = m2
            v, = m3
            if len(old | {g, h, u, v}) < 10:
                continue
            l = line[u, v]
            if p[2, 3] not in S[l]:
                continue
            q = dict(p)
            q.update({(0, 4): g, (1, 4): h, (2, 4): u, (3, 4): v})
            ls = {line[q[i, j], q[i, k]]
                  for i, j, k in itertools.combinations(range(5), 3)}
            key = frozenset(ls)
            if len(ls) < 10 or key in des:
                continue
            des.add(key)
            k = kind(q, 5)
            dc[k] += 1
            if k == 'other':
                dother.append(q)
print('figures of Desargues: %s; time %.1f' % (dict(dc), time.time() - T0))
dother.sort(key=lambda p: sum(len(P[i]) for i in p.values()))
for p in dother[:5]:
    print('  other:', {''.join(map(str, k)): nm(P[i]) for k, i in p.items()})


# quadrangles
def meets(x, y):
    """do the subgroups x, y meet in more than 1?"""
    d = []
    for E, n in (graphs[x], graphs[y]):
        t = {}
        for u, l, v in E:
            t[u, l] = v
            t[v, -l] = u
        d.append(t)
    seen, q, par = {(0, 0)}, [(0, 0)], {(0, 0): 0}
    for s in q:
        for l in L:
            if l == -par[s]:
                continue
            u, v = d[0].get((s[0], l)), d[1].get((s[1], l))
            if u is None or v is None:
                continue
            if (u, v) in seen:
                return True
            seen.add((u, v))
            par[u, v] = l
            q.append((u, v))
    return False


MM = {}


def mt(x, y):
    k = (x, y) if x < y else (y, x)
    if k not in MM:
        MM[k] = meets(*k)
    return MM[k]


qc = collections.Counter()
while time.time() - T0 < 9:
    for _ in range(200):
        a, b, c, d = random.sample(range(len(P)), 4)
        six = [line[i, j] for i, j in
               itertools.combinations((a, b, c, d), 2)]
        if len(set(six)) < 6:
            continue
        qc[mt(six[0], six[5]) + mt(six[1], six[4]) + mt(six[2], six[3])] += 1
print('quadrangles by number of diagonal points:', dict(qc))
print('time %.1f' % (time.time() - T0))
