"""Exact checks for R = LC(X,F_2) x| Z, X the two-sided Fibonacci subshift.

An element of R is a finite set of pairs (k, p): the term 1_[p] u^k is stored as
the function y -> set of shifts j with coefficient 1 in  r delta_y = sum c_j(y) delta_{T^j y}.
Here r is a Python function (window word, centre) -> frozenset of j.  Everything is tested on
all windows of a given length that occur in X.
"""
import itertools
import random
random.seed(5)
SUB = {'a': 'ab', 'b': 'a'}


def sub(w):
    return ''.join(SUB[c] for c in w)


w = 'a'
while len(w) < 60000:
    w = sub(w)
N = 121                       # window length, centre C
C = N // 2
WIN = sorted({w[i:i + N] for i in range(len(w) - N)})
print('windows of length', N, ':', len(WIN), '(Sturmian: N+1 =', N + 1, ')')


# operators: f(word, c) -> frozenset of j, reading the point whose coordinate 0 is word[c]
def U(k):
    return lambda y, c: frozenset([k])


def ind(p, at=0):
    return lambda y, c: frozenset([0]) if y[c + at:c + at + len(p)] == p else frozenset()


def add(f, g):
    return lambda y, c: f(y, c) ^ g(y, c)


def mul(f, g):                # (f g) delta_y = f (g delta_y)
    def h(y, c):
        out = frozenset()
        for j in g(y, c):
            out ^= frozenset(j + i for i in f(y, c + j))
        return out
    return h


def eq(f, g):
    return all(f(y, C) == g(y, C) for y in WIN)


one, zero = U(0), (lambda y, c: frozenset())
u, ui, A, B = U(1), U(-1), ind('a'), ind('b')
e, f1 = A, B
v = add(mul(u, ind('aa')), mul(U(2), ind('ab')))
vi = add(mul(ind('aa'), ui), mul(ind('ab'), U(-2)))
print('v v* = e, v* v = e :', eq(mul(v, vi), e), eq(mul(vi, v), e))
# psi on generators: psi(1_[a]) = 1_{sigma[a]} = 1_[ab], psi(1_[b]) = 1_{sigma[b]} = 1_[aa]
PSI = {'u': (u, v), 'U': (ui, vi), 'a': (A, ind('ab')), 'b': (B, ind('aa')), '1': (one, e)}


def desub(y, c):
    """sigma^{-1} of the point y (needs y[c]=='a'): word x and the position of coordinate 0."""
    i = y.index('a')
    x, pos = [], None
    while i < len(y) - 1:
        if i == c:
            pos = len(x)
        if y[i + 1] == 'b':
            x.append('a')
            i += 2
        else:
            x.append('b')
            i += 1
    return ''.join(x), pos


# psi(r) delta_{sigma x} = sigma (r delta_x): test for random words r in the generators
bad = 0
tests = 0
for _ in range(400):
    word = [random.choice('uUab') for _ in range(random.randint(1, 7))]
    r, s = one, e
    for g in word:
        r, s = mul(r, PSI[g][0]), mul(s, PSI[g][1])
    for y in random.sample(WIN, 40):
        tests += 1
        if y[C] != 'a':
            bad += s(y, C) != frozenset()
            continue
        x, pos = desub(y, C)
        if pos is None:
            continue
        img = set()
        for j in r(x, pos):
            seg = x[pos:pos + j] if j >= 0 else x[pos + j:pos]
            L = len(sub(seg))
            img ^= {L if j >= 0 else -L}
        bad += frozenset(img) != s(y, C)
print('psi(r) = sigma r sigma^-1 on [a], 0 on [b]: failures', bad, 'of', tests)
print('e psi = psi = psi e, (1-e) psi = 0:', all(eq(mul(e, p), p) and eq(mul(p, e), p) and eq(mul(f1, p), zero) and eq(mul(p, f1), zero) for _, p in PSI.values()))


# 3x3 matrices over R: S = SL_3(F_2) placed on the idempotent 1-e = 1_[b]
def mm(X, Y):
    R = [[None] * 3 for _ in range(3)]
    for i, j in itertools.product(range(3), repeat=2):
        t = zero
        for k in range(3):
            t = add(t, mul(X[i][k], Y[k][j]))
        R[i][j] = t
    return R


def E(i, j, r):
    return [[one if a == b else (r if (a, b) == (i, j) else zero) for b in range(3)] for a in range(3)]


def meq(X, Y):
    return all(eq(X[i][j], Y[i][j]) for i in range(3) for j in range(3))


ok = 0
tot = 0
for (i, j), (k, l) in itertools.product([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]):
    for g in 'uUab1':
        P, Q = E(i, j, f1), E(k, l, PSI[g][1])
        tot += 1
        ok += meq(mm(P, Q), mm(Q, P))
print('S commutes with phi(generators):', ok, 'of', tot)
P, Q = E(0, 1, f1), E(1, 2, f1)
print('S is not abelian:', not meq(mm(P, Q), mm(Q, P)))
# finite models: periodic words w_n; windows of w_n w_n w_n occur in X
fib = ['b', 'a']
while len(fib[-1]) < 400:
    fib.append(sub(fib[-1]))
LANG = {L: {w[i:i + L] for i in range(len(w) - L)} for L in (5, 20, 55, 144)}
for z in fib[8:14]:
    L = max(k for k in LANG if k <= len(z))
    per = z * 3
    W = {per[i:i + L] for i in range(len(z))}
    print('period', len(z), 'windows of length', L, 'legal:', W <= LANG[L], ' all of X seen:', W >= LANG[L])
