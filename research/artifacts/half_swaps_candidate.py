"""Check the candidate: six copies of the set of 0/1 sequences with infinitely many zeros.
L z = 1z, R z = 0z, B(1^k 0 w) = 1^k 0 0 w, T(1^k 0 w) = 1^k 0 1 w.
A point is (cell, finite word); the word is a long random start of a sequence."""
import datetime, itertools, random
CELLS = range(6)


def put(h, z):
    if h == '':
        return z
    if h in 'LR':
        return ('1' if h == 'L' else '0') + z
    k = z.index('0')
    return z[:k + 1] + ('0' if h == 'B' else '1') + z[k + 1:]


def take(h, z):
    """Inverse of put; None if z is not in the half h."""
    if h == '':
        return z
    if h in 'LR':
        return z[1:] if z[0] == ('1' if h == 'L' else '0') else None
    k = z.index('0')
    return z[:k + 1] + z[k + 2:] if z[k + 1] == ('0' if h == 'B' else '1') else None


def disjoint(a, b):
    return a[0] != b[0] or {a[1], b[1]} in ({'L', 'R'}, {'B', 'T'})


def swap(a, b):
    assert disjoint(a, b)

    def f(p):
        for x, y in ((a, b), (b, a)):
            if p[0] == x[0]:
                r = take(x[1], p[1])
                if r is not None:
                    return (y[0], put(y[1], r))
        return p
    return f


def word(*fs):
    def g(p):
        for f in fs:
            p = f(p)
        return p
    return g


def same(f, g, n=60):
    for _ in range(n):
        k = random.choice([0, 0, 1, 2, 5])
        z = '1' * k + ''.join(random.choice('01') for _ in range(60)) + '0' * 20
        p = (random.choice(CELLS), z)
        if f(p) != g(p):
            return False
    return True


BR = [(i, h) for i in CELLS for h in ('', 'L', 'R', 'B', 'T')]
PAIRS = [(a, b) for a, b in itertools.combinations(BR, 2) if disjoint(a, b)]


def image(a, c, d):
    """Image of a under (c d) if a is admissible and the image has depth at most 1."""
    for x, y in ((c, d), (d, c)):
        if a == x:
            return y
        if x[1] == '' and a[0] == x[0]:
            return (y[0], a[1]) if y[1] == '' else None
    return a if disjoint(a, c) and disjoint(a, d) else None


print(datetime.datetime.now())
random.seed(1)
bad = 0
for a, b in PAIRS:
    s = swap(a, b)
    bad += not same(word(s, s), lambda p: p)
print('R1 failures', bad, 'of', len(PAIRS))
bad = n = 0
for (a, b), (c, d) in itertools.product(PAIRS, PAIRS):
    a1, b1 = image(a, c, d), image(b, c, d)
    if a1 is None or b1 is None or random.random() > .15:
        continue
    n += 1
    bad += not same(word(swap(c, d), swap(a, b), swap(c, d)), swap(a1, b1), 25)
print('R2 failures', bad, 'of', n, '(random sample)')
bad = 0
for i, j in itertools.permutations(CELLS, 2):
    for u, v in ('LR', 'BT'):
        bad += not same(swap((i, ''), (j, '')), word(swap((i, u), (j, u)), swap((i, v), (j, v))))
print('R3 failures', bad, 'of 60')
for x, y in itertools.product('LR', 'BT'):
    ok = 0
    for i, e, f in itertools.permutations(CELLS, 3):
        c1, c2 = swap((e, ''), (i, x)), swap((e, ''), (i, y))
        ok += same(word(c1, swap((e, y), (f, '')), c1), word(c2, swap((e, x), (f, '')), c2), 2000)
    print('R4', x + y, 'holds for', ok, 'of 120 triples of cells')
print('swap of two cells moves points:', not same(swap((0, ''), (1, '')), lambda p: p))
