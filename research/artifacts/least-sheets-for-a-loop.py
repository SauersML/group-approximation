# Least number of sheets in which a loop on a punctured sphere has a closed lift
# without crossings.  Loop = cyclic word in petals p_1..p_m (p_j winds once round
# point j, counterclockwise; the petals leave the base point in the order 1..m).
# Crossings: linked pairs of lines in the universal cover (Cohen and Lustig).
# Usage: python3 least-sheets-for-a-loop.py          compares spirals with the formula (103 cases)
#        python3 least-sheets-for-a-loop.py empty    tests: sheets <= empty regions + 2, four holes
import sys, itertools

def half(m):
    # counterclockwise order of half edges at the vertex: start of p_j, end of p_j
    o = {}
    for j in range(1, m + 1):
        o[('s', j)] = 2 * j - 2
        o[('e', j)] = 2 * j - 1
    return o

def linked(w, m):
    """unordered linked pairs, each as a pair of positions, one entry per crossing"""
    L = len(w); o = half(m); N = 2 * m
    out = [o[('s', c)] if c > 0 else o[('e', -c)] for c in w]
    inn = [o[('e', c)] if c > 0 else o[('s', -c)] for c in w]
    O = lambda i: out[i % L]
    I = lambda i: inn[(i - 1) % L]
    before = lambda e, x, y: (x - e) % N < (y - e) % N
    res = {}
    for i in range(L):
        for j in range(L):
            if i == j: continue
            a, b, c, d = I(i), O(i), I(j), O(j)
            if len({a, b, c, d}) == 4:
                if before(a, c, b) != before(a, d, b):
                    res[(min(i, j), max(i, j), 0)] = (i, j)
                continue
            if a != c and b == d:                       # same direction
                k = 0
                while O(i + k) == O(j + k) and k <= 4 * L: k += 1
                if k > 4 * L: continue
                s = before(b, a, c)
                t = before(I(i + k), O(i + k), O(j + k))
                if s == t: res[(min(i, j), max(i, j), 1)] = (i, j)
            if a != d and b == c:                       # opposite direction
                k = 0
                while O(i + k) == I(j - k) and k <= 4 * L: k += 1
                if k > 4 * L: continue
                s = before(b, a, d)
                t = before(I(i + k), O(i + k), I(j - k))
                if s == t:
                    p, q = (i, j), ((j - k) % L, (i + k) % L)
                    res[min(p, q) + (2,)] = (i, j)
    return list(res.values())

def degree(w, m, pairs, top):
    L = len(w)
    bad = [[] for _ in range(L)]
    for i, j in pairs:
        if i == j: return None
        bad[max(i, j)].append(min(i, j))
    for d in range(1, top + 1):
        t = [0] * L
        f = {}
        def step(c, x, y):
            """edge c from sheet x to y; returns undo list or None"""
            if c < 0: c, x, y = -c, y, x
            u, v = f.get((c, x)), f.get((-c, y))
            if u is None and v is None:
                f[(c, x)] = y; f[(-c, y)] = x
                return [(c, x), (-c, y)]
            return [] if u == y and v == x else None
        def go(i, used):
            if i == L:
                r = step(w[L - 1], t[L - 1], t[0])
                if r is None: return False
                for k in r: del f[k]
                return True
            for y in range(min(used + 1, d)):
                if any(t[q] == y for q in bad[i]): continue
                r = step(w[i - 1], t[i - 1], y)
                if r is None: continue
                t[i] = y
                ok = go(i + 1, max(used, y + 1))
                for k in r: del f[k]
                if ok: return True
            return False
        if go(1, 1): return d
    return None

def reduce(w):
    s = []
    for c in w:
        if s and s[-1] == -c: s.pop()
        else: s.append(c)
    while len(s) > 1 and s[0] == -s[-1]: s = s[1:-1]
    return s

def spiral(g):
    """rings with points: gaps g_0..g_r, r+2 points; petals p_1..p_{r+1}"""
    r = len(g) - 1; w = []
    for j in range(r, -1, -1):
        w += list(range(j + 1, r + 2)) * g[j]
    return reduce(w), r + 1

def words(m, L):
    A = [c for j in range(1, m + 1) for c in (j, -j)]
    def go(w):
        if len(w) == L:
            if w[0] != -w[-1]: yield list(w)
            return
        for c in A:
            if c != -w[-1]:
                w.append(c); yield from go(w); w.pop()
    for c in A[::2]:
        yield from go([c])

def canon(w):
    L = len(w)
    r = [tuple(w[i:] + w[:i]) for i in range(L)]
    v = [-c for c in reversed(w)]
    s = [tuple(v[i:] + v[:i]) for i in range(L)]
    return max(r + s) == tuple(w) and len(set(r)) == L

def four_holes(top):
    """Sphere with 4 holes whose winding numbers (0 outside) are pairwise different.  Then the
    holes lie in 4 different regions, V - 2 regions are empty, and the question is: sheets <= V?"""
    for L in range(4, top + 1):
        n = eq = more = 0
        for w in words(3, L):
            e = {0} | {sum((c > 0) - (c < 0) for c in w if abs(c) == j) for j in (1, 2, 3)}
            if len(e) < 4 or not canon(w): continue
            P = linked(w, 3); V = len(P)
            D = degree(w, 3, P, V)
            n += 1; more += D is None; eq += D == V
        print('word length', L, 'loops', n, 'sheets = V:', eq, 'more than V:', more, flush=True)

if __name__ == '__main__':
    if sys.argv[1:] == ['empty']:
        four_holes(8); sys.exit()
    fail = 0; n = 0
    print('gaps, crossings, sheets found, formula')
    for r in range(1, 5):
        for g in itertools.product(range(1, 5), repeat=r + 1):
            if sum(g) > 7: continue
            w, m = spiral(g)
            P = linked(w, m)
            D = degree(w, m, P, 9)
            F = 1 + max(g[0], g[-1])
            ok = len(P) == sum(g) - 1 and D == F
            n += 1; fail += not ok
            if not ok or sum(g) <= 4 or set(g) == {1}:
                print(g, len(P), D, F, '' if ok else 'DIFFERENT')
    print('cases', n, 'different', fail)
