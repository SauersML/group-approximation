"""N Fleming-Viot particles on an arbitrary killed Markov chain with m states: exact search for counterexamples to three statements.

w_S(state) = chance that in the end all particles descend from the family S.  After a death of i the value of w_S is the mean over the place of rebirth.
  aging  sum over i in S of L_i w_S <= 0: a family never gains when it alone gets older.
  twins  for i, l in S at the same state x:  sum over y of rate(x,y) (w(y,y) - w(y,x) - w(x,y) + w(x,x)) <= 0, the wall included as a y with the
         killing rate.  If both are dead, first i takes one of the other N-2, then l takes one of the N-1 (Polya's urn).
         If this holds for all families, then so does "aging".
  pair   w(x,x) + w(y,y) - 2 w(x,y) <= 0 for two members of S and all states x, y: more than "twins" needs.
Score = left side / (sum of the absolute values of its terms), between -1 and 1; a positive score is a counterexample.
Everything is calculated in exact fractions, so a sign is certain for the chain that is printed.
Search: random starts, then changes of single rates that are kept if the largest score grows.
Kinds of chains: any       jumps between any two states, killing anywhere
                 symmetric the same with equal rates in both directions
                 line      jumps to neighbours only, killing anywhere
                 end       jumps to neighbours only, killing only at state 1  (the angle in a narrow wedge, folded at the middle, is of this kind)
Run: python3 anychain.py SECONDS [aging|twins|pair ...]
"""
import itertools
import multiprocessing
import random
import sys
import time
from fractions import Fraction as F


def table(N, R, k):
    """Chances w_1 for all states up to exchange of the other particles, or None if the chain does not decide them."""
    m = len(k)
    keys = [(x,) + r for x in range(m) for r in itertools.combinations_with_replacement(range(m), N - 1)]
    pos = {q: i for i, q in enumerate(keys)}
    key = lambda l, s: pos[(s[l],) + tuple(sorted(s[:l] + s[l + 1:]))]
    rows = []
    for s in keys:
        row = {}

        def add(t, v):
            q = key(0, t)
            row[q] = row.get(q, F(0)) + v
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
                            add(s[:i] + (s[j],) + s[i + 1:], k[x] / (N - 1) * (2 if j == 0 else 1))
        rows.append(row)
    rows[0] = {0: F(N), -1: F(1)}
    piv = {}
    for r in rows:
        while True:
            c = min((q for q in r if q >= 0 and r[q] != 0), default=None)
            if c is None:
                return None, key
            f = r[c]
            if c not in piv:
                piv[c] = {q: v / f for q, v in r.items() if v != 0}
                break
            for q, v in piv[c].items():
                r[q] = r.get(q, F(0)) - f * v
    w = [F(0)] * len(keys)
    for c in sorted(piv, reverse=True):
        w[c] = piv[c].get(-1, F(0)) - sum((v * w[q] for q, v in piv[c].items() if q > c), F(0))
    return w, key


def score(what, N, R, k):
    """Largest score over all families and states: (score, family, state, left side)."""
    m = len(k)
    w, key = table(N, R, k)
    if w is None:
        return None

    def win(s, fam):
        return sum((w[key(l, s)] for l in fam), F(0))

    def reborn(s, fam, i, j):
        """i takes the place and the family of j."""
        return s[:i] + (s[j],) + s[i + 1:], (fam | {i}) if j in fam else (fam - {i})

    def dead(s, fam, i):
        return sum((win(*reborn(s, fam, i, j)) for j in range(N) if j != i), F(0)) / (N - 1)

    def both_dead(s, fam, i, l):
        v = F(0)
        for j in range(N):
            if j not in (i, l):
                s1, f1 = reborn(s, fam, i, j)
                v += dead(s1, f1, l)
        return v / (N - 2)

    worst = None
    sizes = range(1, N // 2 + 1) if what == 'aging' else range(2, N)
    for size in sizes:
        fam = frozenset(range(size))
        for s in itertools.product(range(m), repeat=N):
            a = 0 if what == 'aging' else 2
            if list(s[:a]) != sorted(s[:a]) or list(s[a:size]) != sorted(s[a:size]) or list(s[size:]) != sorted(s[size:]):
                continue
            h, terms = win(s, fam), []
            put = lambda i, y: s[:i] + (y,) + s[i + 1:]
            if what == 'aging':
                for i in fam:
                    terms += [R[s[i]][y] * (win(put(i, y), fam) - h) for y in range(m) if y != s[i] and R[s[i]][y]]
                    if k[s[i]]:
                        terms.append(k[s[i]] * (dead(s, fam, i) - h))
            elif what == 'twins':
                x = s[0]
                if s[1] != x:
                    continue
                terms = [R[x][y] * (win((y, y) + s[2:], fam) - 2 * win((x, y) + s[2:], fam) + h) for y in range(m) if y != x and R[x][y]]
                if k[x]:
                    terms.append(k[x] * (both_dead(s, fam, 0, 1) - 2 * dead(s, fam, 0) + h))
            else:
                x, y = s[:2]
                if x == y:
                    continue
                xx, yy = win((x, x) + s[2:], fam), win((y, y) + s[2:], fam)
                terms = [xx - h, yy - h]
            tot, mass = sum(terms, F(0)), sum((abs(t) for t in terms), F(0))
            if mass and (worst is None or tot / mass > worst[0]):
                worst = (tot / mass, size, tuple(q + 1 for q in s), tot)
    return worst


def draw(kind, m, w):
    r = lambda p: F(max(1, round(1000 * w ** random.uniform(-1, 1))), 1000) if random.random() < p else F(0)
    line = kind in ('line', 'end')
    R = [[r(1.0 if line else 0.8) if x != y and (abs(x - y) == 1 or not line) else F(0) for y in range(m)] for x in range(m)]
    if kind == 'symmetric':
        R = [[R[min(x, y)][max(x, y)] for y in range(m)] for x in range(m)]
    k = [r(1.0)] + [F(0)] * (m - 1) if kind == 'end' else [r(0.6) for _ in range(m)]
    return R, k


def climb(job):
    what, kind, N, m, seconds, seed = job
    random.seed(seed)
    start, best, chains, starts, wrong = time.time(), None, 0, 0, 0
    while time.time() - start < seconds:
        R, k = draw(kind, m, random.choice((3.0, 30.0, 1000.0)))
        a, stuck = score(what, N, R, k), 0
        chains, starts = chains + 1, starts + 1
        while a is not None and a[0] <= 0 and stuck < 25 and time.time() - start < seconds:
            R2, k2 = [r[:] for r in R], k[:]
            f = F(max(1, round(1000 * 10 ** random.gauss(0, 0.5))), 1000)
            x, y = random.randrange(m), random.randrange(m)
            if x == y:
                k2[x] *= f
            else:
                R2[x][y] *= f
                if kind == 'symmetric':
                    R2[y][x] = R2[x][y]
            R2 = [[q.limit_denominator(10 ** 6) for q in r] for r in R2]
            k2 = [q.limit_denominator(10 ** 6) for q in k2]
            b = score(what, N, R2, k2)
            chains += 1
            if b is not None and b[0] > a[0]:
                R, k, a, stuck = R2, k2, b, 0
            else:
                stuck += 1
        if a is None:
            continue
        wrong += a[0] > 0
        if best is None or a[0] > best[0][0]:
            best = (a, R, k)
    return what, kind, N, m, chains, starts, wrong, best


CASES = {
    'aging': [('any', 3, 2), ('any', 3, 3), ('any', 3, 4), ('symmetric', 3, 3), ('symmetric', 3, 4), ('line', 3, 4), ('end', 4, 2), ('end', 4, 3), ('end', 4, 4),
              ('end', 5, 2), ('end', 5, 3), ('end', 6, 2), ('end', 6, 3), ('line', 4, 2), ('line', 4, 3), ('any', 4, 2)],
    'twins': [('any', 3, 2), ('any', 3, 3), ('any', 3, 4), ('symmetric', 3, 3), ('symmetric', 3, 4), ('line', 3, 4), ('end', 3, 5), ('end', 4, 2), ('end', 4, 3),
              ('end', 4, 4), ('end', 5, 2), ('end', 5, 3), ('end', 6, 2), ('end', 6, 3), ('line', 4, 2), ('any', 4, 2)],
    'pair': [('any', 3, 2), ('any', 3, 3), ('any', 3, 4), ('symmetric', 3, 3), ('line', 3, 4), ('end', 3, 5), ('end', 4, 2), ('end', 4, 3)]}

if __name__ == '__main__':
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 5
    known = score('aging', 3, [[F(0), F(1)], [F(2), F(0)]], [F(1), F(0)])
    print('check, wedge chain with 3 sites, N = 3: aging', known[3], 'at', known[2], '(by hand -2/13)', flush=True)
    jobs = [(what,) + c + (seconds, 1000 * i + q) for what in (sys.argv[2:] or CASES) for i, c in enumerate(CASES[what]) for q in range(2)]
    with multiprocessing.Pool() as pool:
        for what, kind, N, m, chains, starts, wrong, best in pool.imap(climb, jobs):
            print(f'{what} {kind} N={N} m={m}: {chains} chains from {starts} starts, {wrong} starts end in a counterexample', end='')
            if best:
                a, R, k = best
                print(f'; largest score {float(a[0]):.4e} (family 1..{a[1]}, state {a[2]}, left side {float(a[3]):.3e}), rates {[[float(q) for q in r] for r in R]},'
                      f' killing {[float(q) for q in k]}', end='')
            print(flush=True)
