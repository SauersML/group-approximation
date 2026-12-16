"""Test of the construction for numbered tiles, in the plane (d = 2).

The steps tau and chi are done as permutations (that they are slides of the hole
is Wilson's theorem).  Checked: the tour (1.2), the product of three (2.2), the
paths around a square (3.1), the finite pieces (4.1), the even pieces (4.2) and
two stages of the passage (4.3), with all loads and all counts of steps.
"""
import random, sys, time

L = 4
D = 2
SETS = [((0, 0), (1, 0), (2, 0), (3, 0)),
        ((1, 1), (0, 1), (2, 1), (3, 1)),
        ((0, 2), (1, 2), (2, 2), (3, 2)),
        ((1, 3), (0, 3), (2, 3), (3, 3)),
        ((3, 3), (0, 3), (1, 3), (2, 3))]


def blk(c):
    return (c[0] // L, c[1] // L)


def at(b, o):
    return (L * b[0] + o[0], L * b[1] + o[1])


def white(c):
    return (c[0] + c[1]) % 2 == 0


def simple(w):
    """leave out loops"""
    out, pos = [], {}
    for c in w:
        if c in pos:
            for e in out[pos[c] + 1:]:
                del pos[e]
            del out[pos[c] + 1:]
        else:
            pos[c] = len(out)
            out.append(c)
    return out


def check_path(p, a, b):
    assert p[0] == a and p[-1] == b, (p[0], a, p[-1], b)
    for u, v in zip(p, p[1:]):
        assert abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1


def load(paths):
    n = {}
    for p in paths.values():
        for c in p:
            n[c] = n.get(c, 0) + 1
    return max(n.values()) if n else 0


def cycles(rho):
    seen, out = set(), []
    for x in sorted(rho):
        if x in seen or rho[x] == x:
            continue
        c = [x]
        seen.add(x)
        while rho[c[-1]] != x:
            c.append(rho[c[-1]])
            seen.add(c[-1])
        out.append(c)
    return out


def odd(rho):
    return sum(len(c) - 1 for c in cycles(rho)) % 2


def straight(a, b, first=0):
    p = [a]
    c = list(a)
    for i in (first, 1 - first):
        while c[i] != b[i]:
            c[i] += 1 if b[i] > c[i] else -1
            p.append(tuple(c))
    return p


class Board:
    def __init__(self, cells, hole):
        self.a = {c: c for c in cells}       # cell -> item
        self.a[hole] = 'H'
        self.h = hole
        self.steps = {}                      # block -> number of steps

    def swap(self, u, v):
        a = self.a
        a[u], a[v] = a[v], a[u]
        if self.h == u:
            self.h = v
        elif self.h == v:
            self.h = u

    def count(self, *bs):
        for b in bs:
            self.steps[b] = self.steps.get(b, 0) + 1


def tour(B, blocks, b0, rho, paths, off, m):
    p, q, r, r2 = off
    assert white(p) and not odd(rho)
    assert B.h == at(b0, p)
    for b in blocks:
        for o in off:
            assert rho.get(at(b, o), at(b, o)) == at(b, o)
    before = dict(B.a)
    old = B.steps
    B.steps = {}

    def tau(b, c):
        assert B.h == at(b, p) and c in blocks
        assert abs(b[0] - c[0]) + abs(b[1] - c[1]) == 1
        for o in off:
            B.swap(at(b, o), at(c, o))
        B.count(b, c)

    def chi(x):
        b = blk(x)
        assert B.h == at(b, p)
        B.swap(at(b, q), x)
        B.swap(at(b, r), at(b, r2))
        B.count(b)

    start = {}
    for c in cycles(rho):
        start.setdefault(blk(c[0]), []).append(c)

    def visit(b):
        for c in start.get(b, []):
            chi(c[0])
            trail = [b]
            for x in c:
                for v in paths[x]:
                    if blk(v) != trail[-1]:
                        tau(trail[-1], blk(v))
                        trail.append(blk(v))
                chi(rho[x])
            for u, v in zip(trail[::-1], trail[-2::-1]):
                tau(u, v)

    seen = {b0}
    visit(b0)
    stack = [(b0, iter(((1, 0), (0, 1), (-1, 0), (0, -1))))]
    while stack:
        b, it = stack[-1]
        for e in it:
            c = (b[0] + e[0], b[1] + e[1])
            if c in blocks and c not in seen:
                seen.add(c)
                tau(b, c)
                visit(c)
                stack.append((c, iter(((1, 0), (0, 1), (-1, 0), (0, -1)))))
                break
        else:
            stack.pop()
            if stack:
                tau(b, stack[-1][0])
    assert seen == set(blocks), 'blocks not connected'
    for x, i in before.items():
        assert B.a[rho.get(x, x)] == i
    top = max(B.steps.values()) if B.steps else 0
    assert top <= 4 * D + 6 * L ** D * m, (top, m)
    for b, k in B.steps.items():
        old[b] = old.get(b, 0) + k
    B.steps = old


def first_return(lam, paths, T):
    """lam_T and lam' = lam o lam_T^-1, with their paths"""
    lt, pt, l2, p2 = {}, {}, {}, {}
    for x in lam:
        if x in T:
            if lam[x] != x:
                l2[x] = lam[x]
                p2[x] = paths[x]
            continue
        y, w, back = lam[x], list(paths.get(x, [x])), []
        while y in T:
            w += paths[y][1:]
            back.append(y)
            y = lam[y]
        lt[x] = y
        pt[x] = simple(w)
        if back:
            l2[y] = lam[x]
            v = [y]
            for z in reversed(back):
                v += paths[z][::-1][1:]
            p2[y] = simple(v)
    for r, p in ((lt, pt), (l2, p2)):
        for x in list(r):
            if r[x] == x:
                del r[x]
                p.pop(x, None)
            else:
                check_path(p[x], x, r[x])
    return lt, pt, l2, p2


def after(rho, paths, w, i):
    """(exchange w) o rho if i = 1, rho o (exchange w) if i = 0"""
    a, b = w
    ex = {a: b, b: a}
    dom = set(rho) | {a, b}
    out, po = {}, {}
    for x in dom:
        if i:
            y = rho.get(x, x)
            z = ex.get(y, y)
            v = list(paths.get(x, [x])) + straight(y, z)[1:]
        else:
            y = ex.get(x, x)
            z = rho.get(y, y)
            v = straight(x, y) + list(paths.get(y, [y]))[1:]
        if z != x:
            out[x] = z
            po[x] = simple(v)
            check_path(po[x], x, z)
    return out, po


def three(B, blocks, s, rho, paths):
    """2.2: any even permutation that fixes s"""
    m = max(1, load(paths))
    b0 = blk(s)
    so = (s[0] - L * b0[0], s[1] - L * b0[1])
    sets = [t for t in SETS[:4] if so not in t][:3]
    assert len(sets) == 3 and B.h == s and white(s)
    assert rho.get(s, s) == s and not odd(rho)
    T = [{at(b, o) for b in blocks for o in t} for t in sets]
    before = dict(B.a)
    r1, p1, lam, pl = first_return(rho, paths, T[0])
    assert load(p1) <= m and load(pl) <= 2 * m
    r2, p2, r3, p3 = first_return(lam, pl, T[1])
    assert load(p2) <= 2 * m and load(p3) <= 4 * m
    assert all(x in T[0] or x in T[1] for x in r3)
    if odd(r1):
        w = (at(b0, sets[2][0]), at(b0, sets[2][1]))
        r1, p1 = after(r1, p1, w, 1)
        r2, p2 = after(r2, p2, w, 0)
    if odd(r2):
        w = (at(b0, sets[0][0]), at(b0, sets[0][1]))
        r2, p2 = after(r2, p2, w, 1)
        r3, p3 = after(r3, p3, w, 0)
    for r, p, t in ((r1, p1, sets[0]), (r2, p2, sets[1]), (r3, p3, sets[2])):
        k = load(p)
        assert k <= 8 * m
        for u in (0, 1):
            B.swap(s, at(b0, t[0]))
            B.swap(at(b0, t[2]), at(b0, t[3]))
            B.count(b0)
            if u == 0:
                tour(B, blocks, b0, r, p, t, max(1, k))
    for x, i in before.items():
        assert B.a[rho.get(x, x)] == i
    return m


# ---- around a square (3.1, the plane)

def ring(R, t):
    a, b = -R - t - 1, R + t
    c = [(x, a) for x in range(a, b)] + [(b, y) for y in range(a, b)]
    c += [(x, b) for x in range(b, a, -1)] + [(a, y) for y in range(b, a, -1)]
    return c


def normal(R, e):
    if e[0] == R:
        return (1, 0)
    if e[0] == -R - 1:
        return (-1, 0)
    if e[1] == R:
        return (0, 1)
    assert e[1] == -R - 1
    return (0, -1)


def around(R, E, F, m):
    assert len(E) == len(F) <= 8 * R * m
    out, rings = [], {}
    for i, (e, f) in enumerate(zip(E, F)):
        t = i % (2 * R)
        if t not in rings:
            k = ring(R, t)
            rings[t] = (k, {c: j for j, c in enumerate(k)})
        k, pos = rings[t]
        n, o = normal(R, e), normal(R, f)
        up = [(e[0] + j * n[0], e[1] + j * n[1]) for j in range(t + 1)]
        dn = [(f[0] + j * o[0], f[1] + j * o[1]) for j in range(t, -1, -1)]
        a, b = pos[up[-1]], pos[dn[0]]
        N = len(k)
        if (b - a) % N <= N // 2:
            mid = [k[(a + j) % N] for j in range((b - a) % N + 1)]
        else:
            mid = [k[(a - j) % N] for j in range((a - b) % N + 1)]
        p = simple(up + mid[1:] + dn[1:])
        check_path(p, e, f)
        for c in p:
            assert max(c[0], -c[0] - 1, c[1], -c[1] - 1) >= R
            assert max(c[0], -c[0] - 1, c[1], -c[1] - 1) < 3 * R
        out.append(p)
    assert load(dict(enumerate(out))) <= 6 * m
    return out


def inside(c, R):
    return -R <= c[0] < R and -R <= c[1] < R


# ---- the passage (Section 4), stages 0 .. K-1

def passage(path, reach, K, name):
    t0 = time.time()
    R = [4]
    P = {}
    while len(R) < K + 1:
        S = R[-1] + reach(R[-1])
        far = 0
        for x in range(-S, S):
            for y in range(-S, S):
                p = path((x, y))
                if any(inside(c, R[-1]) for c in p):
                    far = max([far] + [max(c[0] + 1, -c[0], c[1] + 1, -c[1])
                                       for c in p])
        n = max(3 * R[-1] + 8, far)
        R.append((n + 3) // 4 * 4)
    S = R[-1]
    for x in range(-S, S):
        for y in range(-S, S):
            P[(x, y)] = path((x, y))
    pi = {x: p[-1] for x, p in P.items()}
    m = load(P)
    top = R[-1] + 12
    cells = [(x, y) for x in range(-S, S + 4) for y in range(-S, S + 4)]
    cells += [(i, 0) for i in range(S + 4, top + 1)]
    B = Board(cells, (top, 0))
    ray = {}

    def go(i, j):
        d = 1 if j > i else -1
        while i != j:
            B.swap((i, 0), (i + d, 0))
            for c in (i, i + d):
                ray[c] = ray.get(c, 0) + 1
            i += d

    go(top, R[1])
    old, oldp, oldA = {}, {}, set()
    for k in range(K):
        A = {x for x, p in P.items() if any(inside(c, R[k]) for c in p)}
        img = {pi[x] for x in A}
        assert oldA <= A
        for x in A | img:
            assert inside(x, R[k + 1])
        Y, X = sorted(img - A), sorted(A - img)
        inv = {pi[x]: x for x in A}
        E, tail, F, head = [], [], [], []
        for y in Y:
            p = P[inv[y]]
            i = max(j for j, c in enumerate(p) if inside(c, R[k])) + 1
            E.append(p[i])
            tail.append(p[i:][::-1])
        for x in X:
            p = P[x]
            i = min(j for j, c in enumerate(p) if inside(c, R[k])) - 1
            F.append(p[i])
            head.append(p[:i + 1][::-1])
        mid = around(R[k], E, F, m)
        new = {x: pi[x] for x in A}
        newp = {x: P[x] for x in A}
        for y, x, a, b, c in zip(Y, X, tail, mid, head):
            new[y] = x
            newp[y] = a + b[1:] + c[1:]
            assert not any(inside(v, R[k]) for v in newp[y])
        assert load(newp) <= 9 * m
        c, c2 = (R[k + 1], 1), (R[k + 1] + 1, 1)
        if odd(new):
            new[c], new[c2] = c2, c
            newp[c], newp[c2] = [c, c2], [c2, c]
        # rho_k = new o old^-1
        dom = set(new) | set(old)
        rho, rp = {}, {}
        for w in dom:
            z, v = old.get(w, w), new.get(w, w)
            if z != v:
                rho[z] = v
                rp[z] = simple(oldp.get(w, [w])[::-1] + newp.get(w, [w])[1:])
                check_path(rp[z], z, v)
        bk = blk((R[k + 1], 0))
        lo = R[k - 1] if k else 0
        blocks = {bk}
        n = R[k + 1] // 4
        for a in range(-n, n):
            for b in range(-n, n):
                if not (k and inside((4 * a, 4 * b), lo)):
                    blocks.add((a, b))
        for p in rp.values():
            assert all(blk(v) in blocks for v in p)
        assert load(rp) <= 6 * 9 * m
        three(B, blocks, (R[k + 1], 0), rho, rp)
        go(R[k + 1], R[k + 2] if k + 2 < len(R) else top)
        for x in A:
            assert B.a[pi[x]] == x
        old, oldp, oldA = new, newp, A
        print('  stage', k, 'cube', R[k], 'outflow', len(Y), 'moved', len(rho),
              'load', load(rp), flush=True)
    assert max(ray.values()) <= 4
    print(name, 'traffic', m, 'radii', R, 'most steps at a block',
          max(B.steps.values()), 'time %.1f' % (time.time() - t0), flush=True)


def main():
    random.seed(1)
    # 2.2 on random connected sets of blocks with random even permutations
    games = 0
    while games < 150:
        blocks = {(0, 0)}
        for _ in range(random.randrange(0, 7)):
            b = random.choice(sorted(blocks))
            e = random.choice(((1, 0), (0, 1), (-1, 0), (0, -1)))
            blocks.add((b[0] + e[0], b[1] + e[1]))
        cells = [at(b, (i, j)) for b in blocks for i in range(4) for j in range(4)]
        s = random.choice([c for c in cells if white(c)])
        rest = [c for c in cells if c != s]
        k = random.randrange(2, len(rest) + 1)
        mov = random.sample(rest, k)
        im = mov[:]
        random.shuffle(im)
        rho = {a: b for a, b in zip(mov, im) if a != b}
        if odd(rho):
            a, b = mov[0], mov[1]
            ra, rb = rho.get(a, a), rho.get(b, b)
            rho[a], rho[b] = rb, ra
            rho = {x: y for x, y in rho.items() if x != y}
        # shortest paths inside the union of the blocks
        paths = {}
        cs = set(cells)
        for x, y in rho.items():
            prev, todo = {x: None}, [x]
            for u in todo:
                nb = [(u[0] + 1, u[1]), (u[0], u[1] + 1),
                      (u[0] - 1, u[1]), (u[0], u[1] - 1)]
                random.shuffle(nb)
                for v in nb:
                    if v in cs and v not in prev:
                        prev[v] = u
                        todo.append(v)
            p = [y]
            while p[-1] != x:
                p.append(prev[p[-1]])
            paths[x] = p[::-1]
        B = Board(cells, s)
        three(B, blocks, s, rho, paths)
        games += 1
    print('random finite boards', games, 'all right', flush=True)

    K = 2
    passage(lambda c: [c, (c[0] + 1, c[1])], lambda R: 2, K, 'shift')
    passage(lambda c: straight(c, (c[0] + 2, c[1] - 1)), lambda R: 4, K,
            'shift by (2,-1)')

    def pairs(c):
        for k in range(1, 8):
            a, b = (4 ** k - 1, 0), (2 * 4 ** k, 0)
            if c == a:
                return straight(a, b)
            if c == b:
                return straight(b, a)
        return [c]
    passage(pairs, lambda R: 4 * R + 8, K, 'far pairs')

    def local(c):
        b = (c[0] // 5, c[1] // 5)
        g = random.Random(b[0] * 1000003 + b[1])
        l = [(5 * b[0] + i, 5 * b[1] + j) for i in range(5) for j in range(5)]
        k = l[:]
        g.shuffle(k)
        return straight(c, k[l.index(c)])
    passage(local, lambda R: 10, K, 'random in 5 x 5 squares')

    def slide(c):
        # every row moves by its own bounded amount
        return straight(c, (c[0] + (c[1] * c[1]) % 5 - 2, c[1]))
    passage(slide, lambda R: 4, K, 'rows by different amounts')


main()
