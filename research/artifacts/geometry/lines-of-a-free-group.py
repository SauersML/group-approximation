"""Lines of the free group F_3, computed with Stallings foldings only.
For two non-commuting words a, b: all folded quotients of the graph of <a,b>
(every subgroup L >= <a,b> has such a quotient as a free factor), keep those
of rank 2, look for the largest one.  Then test the predictions:
 (1) there is exactly one maximal subgroup of rank 2 that contains a and b;
 (2) two points of a line span the same line;
 (3) Melchior: t2 >= 3 + sum (k-3) t_k for finite sets not on one line."""
import itertools, random, sys, time
T0 = time.time()
MAXLEN = int(sys.argv[1]) if len(sys.argv) > 1 else 2
R = 3
L = [1, -1, 2, -2, 3, -3]


def words(n):
    out = [()]
    for _ in range(n):
        out = [w + (l,) for w in out for l in L if not w or w[-1] != -l]
    return out


def inv(w):
    return tuple(-l for l in reversed(w))


def mul(u, v):
    u = list(u)
    for l in v:
        if u and u[-1] == -l:
            u.pop()
        else:
            u.append(l)
    return tuple(u)


def is_power(w):
    # w = p c^k p^-1 with k > 1
    p = 0
    while p < len(w) - 1 - p and w[p] == -w[-1 - p]:
        p += 1
    c = w[p:len(w) - p]
    n = len(c)
    return any(n % d == 0 and c == c[:d] * (n // d) for d in range(1, n))


def fold(edges, n):
    """edges: list of (u, letter>0, v); vertices 0..n-1, base 0."""
    par = list(range(n))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    while True:
        ch = False
        d = {}
        for u, l, v in edges:
            u, v = f(u), f(v)
            for a, m, b in ((u, l, v), (v, -l, u)):
                b0 = d.get((a, m))
                if b0 is None:
                    d[(a, m)] = b
                elif f(b0) != f(b):
                    par[f(b0)] = f(b)
                    ch = True
        if not ch:
            break
        edges = list({(f(u), l, f(v)) for u, l, v in edges})
    # canonical names from the base
    d = {}
    for u, l, v in edges:
        d[(f(u), l)] = f(v)
        d[(f(v), -l)] = f(u)
    name = {f(0): 0}
    q = [f(0)]
    for x in q:
        for l in L:
            y = d.get((x, l))
            if y is not None and y not in name:
                name[y] = len(name)
                q.append(y)
    E = sorted((name[a], l, name[b]) for (a, l), b in d.items() if l > 0)
    return tuple(E), len(name)


def graph(ws):
    E, n = [], 1
    for w in ws:
        c = 0
        for i, l in enumerate(w):
            t = 0 if i == len(w) - 1 else n
            if t:
                n += 1
            E.append((c, l, t) if l > 0 else (t, -l, c))
            c = t
    return fold(E, n)


def quotients(g):
    seen = {g}
    st = [g]
    while st:
        E, n = st.pop()
        for i in range(n):
            for j in range(i):
                H = [(j if u == i else u, l, j if v == i else v)
                     for u, l, v in E]
                # keep vertex numbers, vertex i is unused now
                h = fold(H, n)
                if h not in seen:
                    seen.add(h)
                    st.append(h)
    return seen


def rank(g):
    return len(g[0]) - g[1] + 1


def contains(g, w):
    d = {}
    for u, l, v in g[0]:
        d[(u, l)] = v
        d[(v, -l)] = u
    x = 0
    for l in w:
        x = d.get((x, l))
        if x is None:
            return False
    return x == 0


def gens(g):
    E, n = g
    path = {0: ()}
    q = [0]
    tree = set()
    for x in q:
        for u, l, v in E:
            for a, m, b in ((u, l, v), (v, -l, u)):
                if a == x and b not in path:
                    path[b] = path[a] + (m,)
                    q.append(b)
                    tree.add((u, l, v))
    return [mul(mul(path[u], (l,)), inv(path[v]))
            for u, l, v in E if (u, l, v) not in tree]


P = []
for n in range(1, MAXLEN + 1):
    for w in words(n):
        if w < inv(w) and not is_power(w):
            P.append(w)
print('points', len(P))
line = {}
lines = {}
for i, j in itertools.combinations(range(len(P)), 2):
    g = graph([P[i], P[j]])
    if rank(g) < 2:
        sys.exit('commuting?')
    if (i, j) in line:
        continue
    Q = [h for h in quotients(g) if rank(h) == 2]
    G = {h: gens(h) for h in Q}
    top = [h for h in Q if all(all(contains(h, w) for w in G[k])
                               for k in Q)]
    assert len(top) == 1, ('prediction 1 fails', P[i], P[j], len(top))
    t = top[0]
    pts = frozenset(k for k, w in enumerate(P) if contains(t, w))
    assert i in pts and j in pts
    for a, b in itertools.combinations(sorted(pts), 2):
        assert line.get((a, b), t) == t, ('prediction 2 fails', a, b)
        line[(a, b)] = t
    lines[t] = pts
    if time.time() - T0 > 100:
        sys.exit('time')
print('lines', len(lines), 'time %.1f' % (time.time() - T0))


def test(A):
    A = set(A)
    c = {}
    for p in lines.values():
        k = len(p & A)
        if k >= 2:
            c[k] = c.get(k, 0) + 1
    if len(A) in c:
        return None
    return c.get(2, 0) - 3 - sum((k - 3) * v for k, v in c.items() if k > 3)


print('all points together: t2 - 3 - sum =', test(range(len(P))))
random.seed(1)
worst = None
done = 0
big = sorted(lines.values(), key=len, reverse=True)
while time.time() - T0 < 100 and done < 20000:
    s = random.randint(5, 14)
    # sets rich in lines: close a few random points under intersections
    A = set(random.sample(range(len(P)), 3))
    while len(A) < s:
        a, b = random.sample(sorted(A), 2)
        x = line[(min(a, b), max(a, b))]
        cand = [k for k in lines[x] if k not in A]
        A.add(random.choice(cand) if cand else random.randrange(len(P)))
    v = test(A)
    if v is None:
        continue
    done += 1
    assert v >= 0, ('prediction 3 fails', [P[k] for k in A])
    if worst is None or v < worst[0]:
        worst = (v, sorted(A))
print('sets tested', done, 'smallest excess', worst[0],
      [P[k] for k in worst[1]])
names = [(1,), (2,), (3,), (1, 2), (2, 3), (1, 2, 3)]
idx = {}
for k, w in enumerate(P):
    idx[w] = k
    idx[inv(w)] = k
if all(w in idx for w in names):
    print('associative law, six points: excess', test(idx[w] for w in names))
print('time %.1f' % (time.time() - T0))
