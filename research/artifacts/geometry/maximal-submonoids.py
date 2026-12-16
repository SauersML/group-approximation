"""Two different k-maximal submonoids X*, U* of a free monoid: is X* n U*
contained in a subgroup of rank at most k-1 of the free group?"""
import itertools, random, time
T0 = time.time()
ALPH = 'abcdef'


def fold(edges, n):
    par = list(range(n))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    while True:
        ch, d = False, {}
        for u, l, v in edges:
            u, v = f(u), f(v)
            for a, m, b in ((u, l, v), (v, l + '-', u)):
                b0 = d.get((a, m))
                if b0 is None:
                    d[(a, m)] = b
                elif f(b0) != f(b):
                    par[f(b0)] = f(b)
                    ch = True
        if not ch:
            break
        edges = list({(f(u), l, f(v)) for u, l, v in edges})
    adj = {}
    for u, l, v in edges:
        adj.setdefault(f(u), []).append((l, f(v)))
        adj.setdefault(f(v), []).append((l + '-', f(u)))
    name, q = {f(0): 0}, [f(0)]
    for x in q:
        for l, y in sorted(adj.get(x, [])):
            if y not in name:
                name[y] = len(name)
                q.append(y)
    E = tuple(sorted({(name[f(u)], l, name[f(v)]) for u, l, v in edges
                      if f(u) in name}))
    return E, len(name)


def minrank(g, stop):
    """smallest rank over all folded quotients; stop early at `stop`"""
    best = len(g[0]) - g[1] + 1
    seen, st = {g}, [g]
    while st and best > stop:
        E, n = st.pop()
        for i in range(n):
            for j in range(i):
                h = fold([(j if u == i else u, l, j if v == i else v)
                          for u, l, v in E], n)
                if h not in seen:
                    seen.add(h)
                    st.append(h)
                    best = min(best, len(h[0]) - h[1] + 1)
        if len(seen) > 4000:
            return None
    return best


def flower(X):
    E, n = [], 1
    for w in X:
        c = 0
        for i, l in enumerate(w):
            t = 0 if i == len(w) - 1 else n
            n += t > 0
            E.append((c, l, t))
            c = t
    return E, n


def meet(X, U):
    """graph whose positive loops at 0 are X* n U* (trimmed product)"""
    (E, n), (F, m) = flower(X), flower(U)
    P = [(a * m + c, l, b * m + d) for a, l, b in E for c, k, d in F
         if l == k]
    for s, t in ((0, 2), (2, 0)):
        r, q = {0}, [0]
        nxt = {}
        for e in P:
            nxt.setdefault(e[s], []).append(e[t])
        for x in q:
            for y in nxt.get(x, []):
                if y not in r:
                    r.add(y)
                    q.append(y)
        P = [e for e in P if e[0] in r and e[2] in r]
    return P, n * m


def splits(w):
    for cut in itertools.product((0, 1), repeat=len(w) - 1):
        out, s = [], 0
        for i, c in enumerate(cut, 1):
            if c:
                out.append(w[s:i])
                s = i
        yield frozenset(out + [w[s:]])


def is_code_word(w, X):
    ok = [True] + [False] * len(w)
    for i in range(1, len(w) + 1):
        ok[i] = any(w.endswith(x, 0, i) and ok[i - len(x)] for x in X
                    if len(x) <= i)
    return ok[-1]


def k_maximal(X):
    k = len(X)
    if any(is_code_word(w, X - {w}) for w in X):
        return False
    sets = {frozenset()}
    for w in X:
        sets = {s | p for s in sets for p in splits(w) if len(s | p) <= k}
    if any(s != X for s in sets):
        return False
    # room for more generators?  only if fewer than k are used
    return True


def check(X, U):
    P, n = meet(X, U)
    if not P:
        return 0, 0
    g = fold(P, n)
    return len(g[0]) - g[1] + 1, minrank(g, len(X) - 1)


S = lambda s: frozenset(s.split())
for X, U in (('a b c', 'a b d'), ('abc dc bab', 'ab cb cd'),
             ('a b cd ce', 'ac bc da ea'),
             ('a b cd ce cf', 'ac bc da ea fa')):
    X, U = S(X), S(U)
    print(sorted(X), sorted(U), 'k =', len(X), 'maximal', k_maximal(X),
          k_maximal(U), '(group rank, smallest rank) =', check(X, U))
random.seed(5)
stat, tried = {}, 0
while time.time() - T0 < 17:
    k = random.choice((2, 3, 3, 4, 4, 5))
    al = ALPH[:random.randint(2, min(6, k + 2))]
    pool = [''.join(random.choice(al) for _ in range(random.choice(
        (1, 2, 2, 3, 3, 4)))) for _ in range(k + 3)]
    base = [frozenset(random.sample(pool, k)) for _ in range(2)]
    # second kind: cut and glue the words of X differently
    if random.random() < .7:
        X = base[0]
        w = [''.join(random.choice(sorted(X)) for _ in range(2))
             for _ in range(k)]
        c = set()
        for y in w:
            i = random.randint(1, len(y))
            c |= {y[:i], y[i:]} - {''}
        c = sorted(c)
        if len(c) < k:
            continue
        base[1] = frozenset(random.sample(c, k))
    X, U = base
    if len(X) < k or len(U) < k or X == U:
        continue
    if not (k_maximal(X) and k_maximal(U)):
        continue
    tried += 1
    a, b = check(X, U)
    key = (k, a, b)
    stat[key] = stat.get(key, 0) + 1
    assert b is None or b <= k - 1, (sorted(X), sorted(U), a, b)
print('pairs of different k-maximal submonoids', tried)
for key in sorted(stat, key=str):
    print('k, rank of the group, smallest rank:', key, stat[key])
