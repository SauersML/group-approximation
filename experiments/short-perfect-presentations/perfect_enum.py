"""Settle every perfect presentation with n generators and total relator length S.

usage: perfect_enum.py n S [settled]
settled = largest total length already settled for n-1 generators (for n >= 3).

Settled means: trivial, or it has a nontrivial finite quotient.
Letters are 0..2n-1, the inverse of x is x^1.

Skipped with a reason (all of these are settled or shorter):
 - relators of length 1, or of length 2 with two generators (a shorter one)
 - n = 2 and one generator occurs exactly once in a relator (cyclic group)
 - a relator x^2 is present and another relator contains xx (a shorter one) or
   the inverse of x (write x instead, same length)
 - n >= 3: a generator occurs once in a relator of length l and k times in the
   others, and S - l + k(l-2) <= settled (eliminate it)
Coset enumeration over <x>: index 1 means cyclic, so trivial. A finite index
above 1 gives a transitive permutation representation, checked at the end.
"""
import sys
import time
from itertools import combinations_with_replacement, permutations, product

T0 = time.time()
LIMIT = 50.0


def words(n, L):
    out = set()

    def rec(w):
        if len(w) == L:
            if w[0] != w[-1] ^ 1:
                out.add(canon(tuple(w)))
            return
        for x in range(2 * n):
            if not w or x != w[-1] ^ 1:
                w.append(x)
                rec(w)
                w.pop()
    rec([])
    return sorted(out)


def canon(w):
    v = tuple(x ^ 1 for x in reversed(w))
    return min(min(u[i:] + u[:i] for i in range(len(u))) for u in (w, v))


def symmetries(n):
    for p in permutations(range(n)):
        for s in product((0, 1), repeat=n):
            yield [2 * p[x >> 1] + ((x & 1) ^ s[x >> 1]) for x in range(2 * n)]


def row(w, n):
    r = [0] * n
    for x in w:
        r[x >> 1] += -1 if x & 1 else 1
    return r


def perfect(rows, n):
    m = [r[:] for r in rows]
    top = 0
    for c in range(n):
        while True:
            nz = [i for i in range(top, len(m)) if m[i][c]]
            if not nz:
                return False
            p = min(nz, key=lambda i: abs(m[i][c]))
            m[top], m[p] = m[p], m[top]
            done = True
            for i in range(top + 1, len(m)):
                q = m[i][c] // m[top][c]
                if q:
                    m[i] = [a - q * b for a, b in zip(m[i], m[top])]
                if m[i][c]:
                    done = False
            if done:
                break
        if abs(m[top][c]) != 1:
            return False
        top += 1
    return True


def cosets(n, rels, sub, maxc):
    """HLT coset enumeration. Returns the closed table or None."""
    k = 2 * n
    tab = [[-1] * k]
    par = [0]

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    def merge(a, b):
        queue = [(a, b)]
        while queue:
            a, b = queue.pop()
            a, b = find(a), find(b)
            if a == b:
                continue
            if a > b:
                a, b = b, a
            par[b] = a
            old = tab[b]
            tab[b] = [-1] * k
            for x in range(k):
                c = old[x]
                if c < 0:
                    continue
                if tab[c][x ^ 1] == b:
                    tab[c][x ^ 1] = -1
                u, v = find(a), find(c)
                if tab[u][x] >= 0:
                    queue.append((tab[u][x], v))
                elif tab[v][x ^ 1] >= 0:
                    queue.append((tab[v][x ^ 1], u))
                else:
                    tab[u][x] = v
                    tab[v][x ^ 1] = u

    def scan(c, w):
        f, i = c, 0
        b, j = c, len(w) - 1
        while True:
            while i <= j and tab[f][w[i]] >= 0:
                f = tab[f][w[i]]
                i += 1
            if i > j:
                if f != b:
                    merge(f, b)
                return True
            while j >= i and tab[b][w[j] ^ 1] >= 0:
                b = tab[b][w[j] ^ 1]
                j -= 1
            if j < i:
                merge(f, b)
                return True
            if i == j:
                tab[f][w[i]] = b
                tab[b][w[i] ^ 1] = f
                return True
            if len(tab) >= maxc:
                return False
            d = len(tab)
            tab.append([-1] * k)
            par.append(d)
            tab[f][w[i]] = d
            tab[d][w[i] ^ 1] = f

    for w in sub:
        if not scan(0, w):
            return None
    c = 0
    while c < len(tab):
        if par[c] == c:
            for w in rels:
                if not scan(c, w):
                    return None
                if par[c] != c:
                    break
            if par[c] == c:
                for x in range(k):
                    if tab[c][x] < 0:
                        if len(tab) >= maxc:
                            return None
                        d = len(tab)
                        tab.append([-1] * k)
                        par.append(d)
                        tab[c][x] = d
                        tab[d][x ^ 1] = c
        c += 1
    live = [c for c in range(len(tab)) if par[c] == c]
    num = {c: i for i, c in enumerate(live)}
    out = [[num[find(y)] for y in tab[c]] for c in live]
    for c in range(len(out)):
        for x in range(k):
            assert out[out[c][x]][x ^ 1] == c
        for w in rels:
            d = c
            for x in w:
                d = out[d][x]
            assert d == c
    return out


def low_index(n, rels, N):
    """Some transitive action on 2..N points, or None."""
    k = 2 * n
    tab = [[-1] * k for _ in range(N)]

    def consistent(used):
        for w in rels:
            for c in range(used):
                f, i = c, 0
                while i < len(w) and tab[f][w[i]] >= 0:
                    f = tab[f][w[i]]
                    i += 1
                if i == len(w):
                    if f != c:
                        return False
                    continue
                b, j = c, len(w) - 1
                while j > i and tab[b][w[j] ^ 1] >= 0:
                    b = tab[b][w[j] ^ 1]
                    j -= 1
                if i == j:
                    y = tab[b][w[i] ^ 1]
                    if y >= 0 and y != f:
                        return False
        return True

    def rec(used):
        if time.time() - T0 > LIMIT:
            return None
        for c in range(used):
            for x in range(k):
                if tab[c][x] < 0:
                    for d in range(min(used + 1, N)):
                        if tab[d][x ^ 1] >= 0:
                            continue
                        tab[c][x] = d
                        tab[d][x ^ 1] = c
                        u = max(used, d + 1)
                        if consistent(u):
                            r = rec(u)
                            if r:
                                return r
                        tab[c][x] = -1
                        tab[d][x ^ 1] = -1
                    return None
        return used if used > 1 else None
    return rec(1)


def parts(S, low, count):
    if count == 0:
        if S == 0:
            yield ()
        return
    for first in range(low, S // count + 1):
        for rest in parts(S - first, first, count - 1):
            yield (first,) + rest


def show(rels):
    return ", ".join("".join("aAbBcCdD"[x] for x in w) for w in rels)


def main():
    n, S = int(sys.argv[1]), int(sys.argv[2])
    settled = int(sys.argv[3]) if len(sys.argv) > 3 else -1
    syms = list(symmetries(n))
    W, R = {}, {}

    def usable(w):
        if len(w) == 2:
            return w[0] == w[1]
        if n == 2:
            c = sum(1 for x in w if x < 2)
            return c != 1 and len(w) - c != 1
        return True

    def get(L):
        if L not in W:
            W[L] = [w for w in words(n, L) if usable(w)]
            for w in W[L]:
                R[w] = (row(w, n), [sum(1 for x in w if x >> 1 == g)
                                    for g in range(n)])
        return W[L]

    def reps(L):
        return [w for w in get(L)
                if w == min(canon(tuple(s[x] for x in w)) for s in syms)]

    count = {"perfect": 0, "eliminated": 0, "trivial": 0, "finite index": 0,
             "low index": 0}
    index, openlist, nontriv = {}, [], []

    def test(rels):
        rows = [R[w][0] for w in rels]
        if not perfect(rows, n):
            return
        for q in rels:
            if len(q) == 2:
                x = q[0] & ~1
                for w in rels:
                    if w is not q and len(w) > 2:
                        if (x | 1) in w:
                            return
                        if any(w[i] == x == w[i - 1] for i in range(len(w))):
                            return
        count["perfect"] += 1
        if n >= 3:
            for i, w in enumerate(rels):
                for g in range(n):
                    if R[w][1][g] == 1:
                        k = sum(R[v][1][g] for j, v in enumerate(rels) if j != i)
                        if S - len(w) + k * (len(w) - 2) <= settled:
                            count["eliminated"] += 1
                            return
        for maxc in (300, 3000):
            for g in range(n):
                t = cosets(n, rels, [(2 * g,)], maxc)
                if t is not None:
                    if len(t) == 1:
                        count["trivial"] += 1
                    else:
                        count["finite index"] += 1
                        index[len(t)] = index.get(len(t), 0) + 1
                        nontriv.append((len(t), rels))
                    return
        r = low_index(n, rels, 7)
        if r:
            count["low index"] += 1
            nontriv.append((-r, rels))
            return
        openlist.append(rels)

    finished = True
    for m in range(n, S // 2 + 1):
        for ls in parts(S, 2, m):
            if sum(1 for l in ls if l >= 3) < n:
                continue
            groups = []
            for L in sorted(set(ls)):
                groups.append((L, ls.count(L)))
            L0, c0 = groups[0]
            firsts = reps(L0)
            rest = []
            if c0 > 1:
                rest.append(list(combinations_with_replacement(get(L0), c0 - 1)))
            for L, c in groups[1:]:
                rest.append(list(combinations_with_replacement(get(L), c)))
            for r1 in firsts:
                for tail in product(*rest):
                    if time.time() - T0 > LIMIT:
                        finished = False
                        break
                    test([r1] + [w for t in tail for w in t])
    print("n", n, "S", S, "length", n + S, "finished", finished)
    print(count, "indices", sorted(index.items()))
    seen = set()
    for i, rels in nontriv:
        key = (i, tuple(len(w) for w in rels))
        if key not in seen:
            seen.add(key)
            print("  nontrivial, index", i, ":", show(rels))
    print("open:", len(openlist))
    for rels in openlist[:40]:
        print("  open:", show(rels))
    print("seconds", round(time.time() - T0, 1))


main()
