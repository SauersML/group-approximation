"""Three or more Fleming-Viot particles on a killed Markov chain: do the quantities whose sign matters have only positive coefficients?

Every rate is a random whole number times a random power of one variable t.  All chances are then quotients of two polynomials in t, reduced to lowest terms.
If a quantity is a quotient of two polynomials in the rates with positive coefficients only, then numerator and denominator in t have only positive
coefficients too (unless t creates a common factor by accident).  That would point to a formula that sums over trees or graphs, and so to a proof of the sign.
One negative coefficient at a quantity that is still positive for all t > 0 says: true here perhaps, but not for that reason.

Quantities for N = 3, w(x,y;z) = chance that {x,y} wins against z, A(x,z) = chance of x when a third particle has just died, M(x,z) = w_1(x;z,z):
  A, M, Delta = w(x,x;z) - P(x outlives z), Theta = 2A - P(x outlives z), pair = 2w(x,y;z) - w(x,x;z) - w(y,y;z),
  twins = sum over y of rate(x,y) pair(x,y;z), the wall included, aging = - (L_x A)(x,z), one = - (L_x w_1)(x;y,z).
Quantity for N >= 4: family = - sum over i in S of L_i w_S, for all families S.
Kinds of chains as in anychain.py.  Run: python3 positivity.py SECONDS (for each kind)
"""
import itertools
import multiprocessing
import random
import sys
import time
from sympy import QQ, symbols

K = QQ.frac_field(symbols('t'))
T, ZERO, ONE = K.gens[0], K.zero, K.one


def table(N, R, k):
    m = len(k)
    keys = [(x,) + r for x in range(m) for r in itertools.combinations_with_replacement(range(m), N - 1)]
    pos = {q: i for i, q in enumerate(keys)}
    key = lambda l, s: pos[(s[l],) + tuple(sorted(s[:l] + s[l + 1:]))]
    rows = []
    for s in keys:
        row = {}

        def add(t, v):
            q = key(0, t)
            row[q] = row.get(q, ZERO) + v
        for i in range(N):
            x = s[i]
            for y in range(m):
                if y != x and R[x][y]:
                    add(s, -R[x][y])
                    add(s[:i] + (y,) + s[i + 1:], R[x][y])
            if k[x]:
                add(s, -k[x])
                if i:
                    for j in range(N):
                        if j != i:
                            add(s[:i] + (s[j],) + s[i + 1:], k[x] * K(2 if j == 0 else 1) / K(N - 1))
        rows.append(row)
    rows[0] = {0: K(N), -1: ONE}
    piv = {}
    for r in rows:
        while True:
            c = min((q for q in r if q >= 0 and r[q]), default=None)
            if c is None:
                return None, key
            f = r[c]
            if c not in piv:
                piv[c] = {q: v / f for q, v in r.items() if v}
                break
            for q, v in piv[c].items():
                r[q] = r.get(q, ZERO) - f * v
    w = [ZERO] * len(keys)
    for c in sorted(piv, reverse=True):
        w[c] = piv[c].get(-1, ZERO) - sum((v * w[q] for q, v in piv[c].items() if q > c), ZERO)
    return w, key


def outlive(R, k):
    """p(x,z) = P(x outlives z), two independent particles without rebirth."""
    m = len(k)
    rows = []
    for x in range(m):
        for z in range(m):
            row = {x * m + z: ZERO, -1: -k[z]}
            for a, b, c in ((x, z, 0), (z, x, 1)):
                for y in range(m):
                    if y != a and R[a][y]:
                        q = y * m + b if c == 0 else b * m + y
                        row[q] = row.get(q, ZERO) + R[a][y]
                        row[x * m + z] -= R[a][y]
                row[x * m + z] -= k[a]
            rows.append(row)
    piv = {}
    for r in rows:
        while True:
            c = min((q for q in r if q >= 0 and r[q]), default=None)
            if c is None:
                return None
            f = r[c]
            if c not in piv:
                piv[c] = {q: v / f for q, v in r.items() if v}
                break
            for q, v in piv[c].items():
                r[q] = r.get(q, ZERO) - f * v
    p = [ZERO] * (m * m)
    for c in sorted(piv, reverse=True):
        p[c] = piv[c].get(-1, ZERO) - sum((v * p[q] for q, v in piv[c].items() if q > c), ZERO)
    return lambda x, z: p[x * m + z]


def quantities(N, R, k):
    m = len(k)
    w, key = table(N, R, k)
    if w is None:
        return
    r = range(m)
    if N == 3:
        p = outlive(R, k)
        if p is None:
            return
        one = lambda x, y, z: w[key(0, (x, y, z))]
        two = lambda x, y, z: ONE - one(z, x, y)
        A = lambda x, z: (two(x, x, z) + one(x, z, z)) / K(2)
        pair = lambda x, y, z: K(2) * two(x, y, z) - two(x, x, z) - two(y, y, z)
        for x in r:
            for z in r:
                yield 'A', A(x, z)
                yield 'M', one(x, z, z)
                yield 'Delta', two(x, x, z) - p(x, z)
                yield 'Theta', K(2) * A(x, z) - p(x, z)
                yield 'twins', sum((R[x][y] * pair(x, y, z) for y in r if y != x), ZERO) + k[x] * one(x, z, z)
                yield 'aging', k[x] * A(x, z) + sum((R[x][y] * (A(x, z) - A(y, z)) for y in r if y != x), ZERO)
                for y in r:
                    if y < x:
                        yield 'pair', pair(x, y, z)
                    if y <= z:
                        yield 'one', k[x] * one(x, y, z) + sum((R[x][v] * (one(x, y, z) - one(v, y, z)) for v in r if v != x), ZERO)
        return
    for size in range(1, N // 2 + 1):
        W = lambda s: sum((w[key(l, s)] for l in range(size)), ZERO)
        for s in itertools.product(r, repeat=N):
            if list(s[:size]) != sorted(s[:size]) or list(s[size:]) != sorted(s[size:]):
                continue
            h, tot = W(s), ZERO
            for i in range(size):
                x = s[i]
                tot += sum((R[x][y] * (h - W(s[:i] + (y,) + s[i + 1:])) for y in r if y != x), ZERO)
                if k[x]:
                    e = ZERO
                    for j in range(N):
                        if j != i:
                            b = s[:i] + (s[j],) + s[i + 1:]
                            e += sum((w[key(l, b)] for l in range(size) if j < size or l != i), ZERO)
                    tot += k[x] * (h - e / K(N - 1))
            yield f'family of {size}', tot


def signs(q):
    """'+' all coefficients positive (or 0), '-' the quantity is negative somewhere on t = 1/8..8, 'm' mixed signs but positive at those points."""
    if not q:
        return '0'
    n, d = [c for _, c in q.numer.terms()], [c for _, c in q.denom.terms()]
    if (min(n) > 0 and min(d) > 0) or (max(n) < 0 and max(d) < 0):
        return '+'
    ev = lambda f, v: sum(c * v ** e[0] for e, c in f.terms())
    vals = [ev(q.numer, v) / ev(q.denom, v) for v in (QQ(1, 8), QQ(1, 4), QQ(1, 2), QQ(1), QQ(2), QQ(4), QQ(8))]
    return '-' if min(vals) < 0 else 'm'


def work(job):
    kind, N, m, seconds, seed = job
    random.seed(seed)
    start, count, chains, example = time.time(), {}, 0, {}
    line = kind in ('line', 'end')
    while time.time() - start < seconds:
        rate = lambda: K(random.randint(1, 9)) * T ** random.randint(0, 3)
        R = [[rate() if x != y and (abs(x - y) == 1 or not line) else ZERO for y in range(m)] for x in range(m)]
        if kind == 'symmetric':
            R = [[R[min(x, y)][max(x, y)] for y in range(m)] for x in range(m)]
        k = [rate() if x == 0 or kind != 'end' else ZERO for x in range(m)]
        chains += 1
        for name, q in quantities(N, R, k):
            c = count.setdefault(name, {})
            s = signs(q)
            c[s] = c.get(s, 0) + 1
            if s in 'm-' and (name, s) not in example:
                example[name, s] = f'{name} {s}: {q}, rates {R}, killing {k}'[:600]
    return kind, N, m, chains, count, example


if __name__ == '__main__':
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 5
    cases = [('any', 3, 2), ('end', 3, 2), ('end', 3, 3), ('line', 3, 3), ('symmetric', 3, 3), ('any', 3, 3), ('end', 4, 2), ('end', 4, 3), ('end', 5, 2), ('end', 6, 2), ('any', 4, 2), ('end', 3, 4)]
    with multiprocessing.Pool() as pool:
        for kind, N, m, chains, count, example in pool.imap(work, [c + (seconds, i) for i, c in enumerate(cases)]):
            print(f'{kind} N={N} m={m}: {chains} chains; + all coefficients positive, m mixed but positive at 7 points, - negative somewhere')
            for name, c in count.items():
                print('    ', name, c)
            for e in example.values():
                print('       first', e)
            sys.stdout.flush()
