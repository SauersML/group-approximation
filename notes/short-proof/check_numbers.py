"""THESE ARE TESTS ON EXAMPLES. THEY ARE NOT A PROOF, and they do not replace one.

check_numbers.py tests statements of "A group that finite matrices cannot imitate" (version 13) on random examples.
Needs only numpy.  Run: python3 check_numbers.py [rounds]    (10 rounds by default)

Section 1 and Detail A are tested by letting the moves act on random states of the hotel; there is no rounding there.
Everything else uses random d x d matrices with small d, and floating point numbers.
Not tested: what is said about every model of G (there is none), so neither Lemma 4 in general nor the theorems.
Inside the repository it also looks whether the pages that quote these numbers have the present ones (letter P).
In the table at the end each line is one statement:
  '='   worst = the largest difference between the two sides that was found; it must be below 1e-7
  '<='  worst = the largest value of (left side)/(right side) that was found; it must be at most 1
"""
import random
import re
import sys
from pathlib import Path

import numpy as np

ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 10
rng = np.random.default_rng(11)
random.seed(11)
table = {}


def note(name, kind, value):
    _, worst, tests = table.get(name, (kind, -np.inf, 0))
    table[name] = (kind, max(worst, float(value)), tests + 1)


def eq(name, a, b):
    note(name, '=', np.max(np.abs(np.asarray(a) - np.asarray(b))))


def le(name, a, b):
    note(name, '<=', a / b if b > 1e-12 else (0 if a < 1e-9 else 9))


# ==================================================================== Section 1 and Detail A: the hotel
# A lamp is a tuple (k, i, j, ...): room k, then the rest of the sequence. Ones at the end are left out.
# A state is a pair (finite set of lit lamps, sign 0 or 1).
def cut(t):
    while t and t[-1] == 1:
        t = t[:-1]
    return t


def head(t):
    return t[0] if t else 1


def lamps(f):
    return lambda st: (frozenset(map(f, st[0])), st[1])


def do(*moves):                                        # the last move is done first
    def run(st):
        for m in reversed(moves):
            st = m(st)
        return st
    return run


def p(k):
    return lamps(lambda t: cut(({0: k, k: 0}.get(head(t), head(t)),) + t[1:]))


sigma = lamps(lambda t: cut(t[1:]) if head(t) == 0 else cut((0,) + t))
x = lambda st: (st[0] ^ {(0,)}, st[1])
c = lambda st: (st[0], st[1] ^ 1)
nothing = lambda st: st


class Program:
    """rearranges T by f (inverse: g), then flips the sign if the number of lit lamps in J is odd"""
    def __init__(self, f, g, J):
        self.f, self.g, self.J = f, g, J

    def __mul__(self, o):
        return Program(lambda t: self.f(o.f(t)), lambda t: o.g(self.g(t)), lambda t: self.J(t) ^ o.J(self.g(t)))

    def inverse(self):
        return Program(self.g, self.f, lambda t: self.J(self.f(t)))

    def copy(self, rooms):                             # one copy in each room k with rooms(k)
        def on(F):
            return lambda t: cut((head(t),) + F(cut(t[1:]))) if rooms(head(t)) else t
        return Program(on(self.f), on(self.g), lambda t: rooms(head(t)) and self.J(cut(t[1:])))

    def __call__(self, st):
        lit = frozenset(t if head(t) == 0 else self.f(t) for t in st[0])
        return lit, st[1] ^ (sum(head(t) != 0 and self.J(t) for t in lit) & 1)


def move_rooms(f):                                     # f is its own inverse
    F = lambda t: cut((f(head(t)),) + t[1:])
    return Program(F, F, lambda t: False)


def iota_map(t):
    i, j = head(t), head(t[1:])
    if i % 2 == 0:
        return cut((2**(i // 2) * (j - 1) - 1,) + t[2:]) if j % 2 == 0 else t
    q, m = 0, i + 1
    while m % 2 == 0:
        m, q = m // 2, q + 1
    return cut((2 * q, m + 1) + t[1:])


room = lambda k: (lambda r: r == k)
every = lambda r: True
even = lambda r: r % 2 == 0
W = lambda i, j: move_rooms(lambda k: {i: j, j: i}.get(k, k))
z = Program(lambda t: t, lambda t: t, lambda t: True)
f1 = move_rooms(lambda k: k + 1 if k % 2 else k - 1)
f2 = move_rooms(lambda k: k if k == 1 else (k + 1 if k % 2 == 0 else k - 1))
iota = Program(iota_map, iota_map, lambda t: False)
S = [z, W(1, 2), f1, f2, iota]
S = S + [s.copy(even) for s in S]
F, IOTA = 2, 4                                         # places of f and iota in S


def word_infinity(k):
    """s_infinity for s = S[k], as a word in the elements of S (Detail A)"""
    ev = [k + 5] if k < 5 else [IOTA, F, k, F, IOTA]
    return ev + [F] + ev + [F]


def random_state():
    def lamp():
        return cut((random.choice((0, 0, 1, 2, 3, 4, 5)),) + tuple(random.choice((1, 1, 2, 3, 4, 6)) for _ in range(random.randrange(4))))
    lit = frozenset(lamp() for _ in range(random.randrange(1, 9)))
    return lit ^ (frozenset({(0,)}) if random.random() < .3 else frozenset()), random.randrange(2)


def same(name, m1, m2):
    for _ in range(4):
        st = random_state()
        note(name, '=', m1(st) != m2(st))


def test_hotel():
    for k in range(10):
        le('A  s_oo is a product of at most 12 elements of S', len(word_infinity(k)), 12)
        for _ in range(ROUNDS):
            same('A  s_oo is that product', S[k].copy(every), do(*[S[i] for i in word_infinity(k)]))
    step = f1 * f2
    for _ in range(10 * ROUNDS):
        b, b2, s = random.choice(S), random.choice(S), random.choice(S)
        for _ in range(random.randrange(3)):
            b, b2 = b * random.choice(S), random.choice(S) * b2
        j, k = random.sample(range(1, 7), 2)
        bk, zk, xk, xj = b.copy(room(k)), z.copy(room(k)), do(p(k), x, p(k)), do(p(j), x, p(j))
        same('1  s^2 = 1 for the ten programs', do(s, s), nothing)
        same("1  (bb')_k = b_k b'_k", (b * b2).copy(room(k)), do(bk, b2.copy(room(k))))
        same("1  (bb')_oo = b_oo b'_oo", (b * b2).copy(every), do(b.copy(every), b2.copy(every)))
        same("1  copies in different rooms commute", do(bk, b2.copy(room(j))), do(b2.copy(room(j)), bk))
        same('1  (1) b_k = p_k sigma b sigma p_k', bk, do(p(k), sigma, b, sigma, p(k)))
        same('1  (2) p_j b_k = b_k p_j', do(p(j), bk), do(bk, p(j)))
        same('1  (3) x b = b x', do(x, b), do(b, x))
        same('1  (4) z_k x_k = c x_k z_k', do(zk, xk), do(c, xk, zk))
        same('1  (4) z_k x_j = x_j z_k', do(zk, xj), do(xj, zk))
        same('1  c = z_1 x_1 z_1 x_1', c, do(z.copy(room(1)), p(1), x, p(1), z.copy(room(1)), p(1), x, p(1)))
        if k > 1:
            same('1  b_k = W_1k b_1 W_1k', bk, do(W(1, k), b.copy(room(1)), W(1, k)))
            same('1  p_k = W_1k p_1 W_1k', p(k), do(W(1, k), p(1), W(1, k)))
        ev = b.copy(even)
        same('A  g_oo = g_ev f g_ev f', b.copy(every), do(ev, f1, ev, f1))
        same("A  g_2 = g_ev (ff') g_ev^-1 (ff')^-1", b.copy(room(2)), do(ev, step, ev.inverse(), step.inverse()))
        same('A  (s_ev)_ev = iota f s_ev f iota', s.copy(even).copy(even), do(iota, f1, s.copy(even), f1, iota))
        same("A  (ff')^2 W_12 (ff')^-2 = W_46", do(step, step, W(1, 2), step.inverse(), step.inverse()), W(4, 6))


# ==================================================================== lists of matrices: arrays of shape (length, d, d)
def star(m):
    return np.conj(np.swapaxes(m, -1, -2))


def size2(Y):                                          # |Y|^2
    return float(np.sum(np.abs(Y)**2) / Y.shape[-1])


def size(Y):
    return size2(Y)**.5


def total(Y):                                          # sum of m m^*
    return np.einsum('iab,ibc->ac', Y, star(Y))


def gauss(k, d):
    return rng.normal(size=(k, d, d)) + 1j * rng.normal(size=(k, d, d))


def unitary(d):
    return np.linalg.qr(gauss(1, d)[0])[0]


def reflection(d):                                     # unitary with square 1
    u = unitary(d)
    return (u * rng.choice([-1., 1.], d)) @ star(u)


def turn(d, noise):                                    # unitary, near 1 if noise is small
    k = gauss(1, d)[0]
    e, u = np.linalg.eigh(noise * (k + star(k)) / d)
    return (u * np.exp(1j * e)) @ star(u)


def mixture(lists, probabilities=None):
    if probabilities is None:
        probabilities = np.ones(len(lists)) / len(lists)
    return np.concatenate([q**.5 * L for q, L in zip(probabilities, lists)])


def product(*lists):
    P = lists[0]
    for L in lists[1:]:
        P = np.einsum('iab,jbc->ijac', P, L).reshape(-1, L.shape[1], L.shape[1])
    return P


def rotate(L):                                         # one zero is added before
    L = np.concatenate([L, 0 * L[:1]])
    return np.tensordot(unitary(len(L)), L, axes=1)


def fill(Z, eta=0.):                                   # Z^+ of Lemma "Filling up"
    d = Z.shape[1]
    e, u = np.linalg.eigh(np.eye(d) - (1 - eta) * total(Z))
    return np.concatenate([(1 - eta)**.5 * Z, [(u * np.maximum(e, 0)**.5) @ star(u)]])


def bounded(k, d, commuting_with=()):                  # bounded list of k matrices m = m^* of very different sizes
    y = gauss(k, d)
    y = y + star(y)
    for w in commuting_with:
        y = (y + w @ y @ w) / 2
    y = y * np.exp(rng.normal(size=(k, 1, 1)) * rng.choice([.2, 1, 3]))
    return y / np.linalg.eigvalsh(total(y))[-1]**.5 * rng.uniform(.3, 1)


def full(d, commuting_with=()):                        # full list, members m = m^*
    Y = fill(bounded(rng.integers(1, 4), d, commuting_with))
    if rng.random() < .5:
        return Y
    return mixture([Y, fill(bounded(2, d, commuting_with)), np.eye(d)[None]])


# The map Sigma_X of Detail C, as a d^2 x d^2 matrix. With two lists of equal length: the sum of all m <m', .>.
def Sigma(X, X2=None):
    v = X.reshape(len(X), -1)
    w = v if X2 is None else X2.reshape(len(X2), -1)
    return v.T @ w.conj() / X.shape[-1]


def times_left(A, C, B=None):                          # Sigma of the product list AX, from C = Sigma of X
    d = A.shape[-1]
    B = A if B is None else B
    return np.einsum('kxa,abce,kyc->xbye', A, C.reshape(d, d, d, d), B.conj(), optimize=True).reshape(d*d, d*d)


def times_right(C, A, B=None):                         # Sigma of the product list XA
    d = A.shape[-1]
    B = A if B is None else B
    return np.einsum('kbx,abce,key->axcy', A, C.reshape(d, d, d, d), B.conj(), optimize=True).reshape(d*d, d*d)


def Sigma_H(Y, C, Y2=None):                            # Sigma of YYY Q YYY, from C = Sigma of Q
    for _ in range(3):
        C = times_right(times_left(Y, C, Y2), Y, Y2)
    return C


def hermitian_basis(d):
    U = np.eye(d*d).reshape(-1, d, d)
    up = [i for i in range(d*d) if i // d < i % d]
    return np.concatenate([U[::d+1], (U + star(U))[up] / 2**.5, 1j * (U - star(U))[up] / 2**.5])


def pieces(X):                                         # sizes a_h and pieces v_h = v_h^* of a symmetric list
    d = X.shape[-1]
    B = hermitian_basis(d)                             # in this basis Sigma_X is a real matrix
    co = np.einsum('iab,kab->ki', B.conj(), X)
    a, V = np.linalg.eigh((co.T @ co.conj()).real / d)
    k = a > 1e-13
    return a[k], np.einsum('ih,iab->hab', V[:, k], B) * (d * a[k, None, None])**.5


def score_from(a, v, C, thinner=1.):                   # the score, from the pieces of X and Sigma of Z
    d = v.shape[-1]
    b, V = np.linalg.eigh(C)
    k = b > 1e-14
    u = V.T[k].reshape(-1, d, d) * (d * b[k, None, None])**.5
    weights = np.sum(np.abs(np.einsum('iab,hbc->ihac', u, v))**2, (2, 3)) / d
    return float(np.sum(weights * a / (a + b[k, None] / thinner)))


def score(X, Z):                                       # m_X(Z)
    return score_from(*pieces(X), Sigma(Z))


def right_by(v):                                       # u -> uv, on matrices written as vectors
    return np.kron(np.eye(len(v)), v.T)


def cost(rules, a, v, Z):                              # the right side of (guess)
    U = Z.reshape(len(Z), -1).T
    return sum(np.sum(np.abs(B @ U - right_by(vh) @ U)**2) / Z.shape[-1] + ah * np.sum(np.abs(B)**2)
               for B, ah, vh in zip(rules, a, v))


# ==================================================================== Section 5
def test_lists(d):
    X, u, s = full(d), unitary(d), reflection(d)
    q = u @ turn(d, .3)
    a, v = pieces(rotate(X))
    eq('C  the pieces are a rotation of the list', Sigma(v), Sigma(X))
    eq('5  the pieces of a full symmetric list: sum v_h^2 = 1', total(v), np.eye(d))
    le("5  |uZu^-1 - wZw^-1| <= 2|u-w|", size(u @ X @ star(u) - q @ X @ star(q)), 2 * size((u - q)[None]))
    # Lemma "Filling up"
    Z, eta = rotate(bounded(2, d)), rng.choice([.25, .03, .003])
    r, Zp = turn(d, rng.choice([.01, .3, 2])), fill(Z, eta)
    moved = lambda L: size(r @ L @ star(r) - L)
    eq('5  Lemma 6: Z^+ is full', [total(Zp), total(star(Zp))], [np.eye(d)] * 2)
    eq('5  Lemma 6: Z^+ is symmetric', Sigma(Zp), Sigma(star(Zp)))
    le('5  Lemma 6 (i): Z^+ is moved by at most nu/sqrt(eta)', moved(Zp), moved(Z) / eta**.5)
    k = rng.integers(3)
    small = 10.**-rng.uniform(1, 6)
    Z = [(1 - small) * X, X + small * (s @ X @ s - X), X + small * (lambda g: g + star(g))(gauss(len(X), d))][k]
    Z = Z / max(1, np.linalg.eigvalsh(total(Z))[-1])**.5
    eta = size(Z - X)
    if 1e-9 < eta <= .25:
        le("5  Lemma 6 (ii): |Z^+ - X| <= 2 sqrt(eta)", size(fill(Z, eta) - np.concatenate([X, 0 * X[:1]])), 2 * eta**.5)
    # Detail B
    lam = np.sign(rng.normal(size=d)) * np.exp(1j * rng.normal(size=d) * rng.choice([.01, .3, 1.5]))
    g = (u * lam) @ star(u)
    rounded = (u * np.where(lam.real >= 0, 1, -1)) @ star(u)
    m = gauss(1, d)[0] * .5
    U, _, V = np.linalg.svd(m)
    for name, norm in [('|.|', lambda y: size(y[None])), ('||.||', lambda y: np.linalg.norm(y, 2))]:
        le('B  rounding to square 1, in ' + name, norm(g - rounded), norm(g @ g - np.eye(d)))
        le('B  rounding to a unitary matrix, in ' + name, norm(m - U @ V), norm(star(m) @ m - np.eye(d)))


# ==================================================================== Section 3
# A model without errors in which the copies are independent: s_i acts on the i-th of n+1 tensor factors, the last one is "all other rooms".
def on_factors(s, places, n):
    m = np.eye(1)
    for k in range(n):
        m = np.kron(m, s if k in places else np.eye(2))
    return m


SZ, SX = np.diag([1., -1.]), np.array([[0., 1.], [1., 0.]])


def test_copies_are_free(n):
    d, everywhere = 2**(n+1), range(n+1)
    act = lambda s, places: np.kron(on_factors(s, places, n+1), on_factors(s, places, n+1))
    if rng.random() < .5:
        Z = bounded(2, d)
    else:                                              # here the inequality becomes an equality for large q
        Z = np.array([sum(rng.random() * on_factors(s, [i], n+1) for i in range(n)) for s in (SZ, SX)])
        Z = Z / max(1, np.linalg.eigvalsh(total(Z))[-1])**.5
    Z = Z.reshape(2, -1).T
    length = lambda y: (np.sum(np.abs(y)**2) / d)**.5
    q = 10.**rng.integers(1, 9)
    theta = (4 * 2 * n / (2*q + 1))**.5                # |S| = 2 here
    Lam = []
    for i in range(n):
        O = [act(s, [k]) for s in (SZ, SX) for k in range(n) if k != i] + [act(s, [k for k in everywhere if k != i]) for s in (SZ, SX)]
        e, u = np.linalg.eigh(sum(np.eye(d*d) + g for g in O) / (2 * len(O)))
        Lam.append((u * np.clip(e, 0, 1)**q) @ u.T)
        w = Lam[i] @ Z
        for g in O:
            le('3  (forget): |(1-g) L_i v| <= theta |v|', length(w - g @ w), theta * length(Z))
    for s in (SZ, SX):
        u = Z - act(s, everywhere) @ Z
        vs = [Z - act(s, [i]) @ Z for i in range(n)]
        ys = [L @ vi for L, vi in zip(Lam, vs)]
        G = max(map(length, vs + [Z - act(s, [k for k in everywhere if k != i]) @ Z for i in range(n)]))
        le('3  sum |y_i|^2 <= |u|^2 + n^2 theta (gamma E)^2', sum(length(y)**2 for y in ys), length(u)**2 + n*n * theta * G**2)


# ==================================================================== Section 4, Steps 1 to 3
def test_step_1_of_counting():                         # eigenvalues >= 0 with average 1/6 (lambda = 1): how many are > 7/10?
    D = int(rng.integers(1, 60))
    if rng.random() < .5:                              # as many as possible just above 7/10, the rest 0
        k = int(D / 6 / .7000001)
        t = np.array([.7000001] * k + [0.] * (D - k))
    else:
        t = rng.random(D)**rng.choice([1, 3, 9])
        t = t * D / 6 / t.sum()
    le('4  Step 1: average <= 1/6, then at most D/4 eigenvalues are > 7/10', np.sum(t > .7), D / 4)


def test_doubling():
    k = 2 * int(rng.integers(1, 4))                    # the space is C^2 (room n+1) times C^k (room i and the rest)
    L2 = lambda y: size2(y[None])
    L = lambda y: L2(y)**.5
    g = unitary(2*k)                                   # everything is seen in a random basis
    see = lambda m: g @ m @ star(g)
    zz = see(np.kron(SZ, np.eye(k)))                   # the check z'
    xx = see(np.kron(SX, np.eye(k)))                   # the switch x'; the check carries it to -xx
    s = see(np.kron(np.eye(2), reflection(k)))         # s_i: it commutes with both
    P = lambda m: (m + zz @ m @ zz) / 2
    move = lambda m: s @ m @ s
    scale = 10.**rng.uniform(-1, 1)
    a, b = gauss(2, 2*k)
    b = scale * b
    if rng.random() < .5:                              # then a + x'b = 0: without P the two would cancel completely
        b = -xx @ a
    ip = lambda y, y2: np.trace(star(y) @ y2) / len(y)
    eq("4  Step 2: Pa and x'Pb are perpendicular", ip(P(a), xx @ P(b)) / (L(a) * L(b)), 0)
    le('4  Step 2: |Pa| <= |a|', L(P(a)), L(a))
    r = turn(2*k, rng.choice([.001, .01, .1]))         # a switch that the check does not carry exactly to its negative
    x2 = r @ xx @ star(r)
    gap = np.linalg.norm(zz @ x2 @ zz + x2, 2)
    le("4  Step 2: |<Pa,x'Pb>| <= (1/2) ||z'x'z'+x'|| |a||b|", abs(ip(P(a), x2 @ P(b))), gap / 2 * L(a) * L(b))
    # v within 1/20 of a matrix that z' leaves alone; this matrix stands for P Lambda_i v
    pairs = []
    for size_ in (1., scale):
        calm = P(gauss(1, 2*k)[0])
        calm = calm / L(calm)
        if rng.random() < .5:
            v = calm * 20/19                           # the worst case: P Lambda_i v = (19/20) v
        else:
            e = gauss(1, 2*k)[0]
            v = calm + e / L(e) / 21
        if L(calm - v) > L(v) / 20 * (1 + 1e-9):
            raise SystemExit('bad example in test_doubling')
        pairs.append((size_ * calm, size_ * v))
    (Pv, v), (Pw, w) = pairs
    le('4  Step 2: 9/10 |v|^2 <= |P Lambda_i v|^2', .9 * L2(v), L2(Pv))
    u = Pv + xx @ Pw
    eq('4  Step 2: |u|^2 = |P Lambda_i v|^2 + |P Lambda_i w|^2', L2(u) / (L2(Pv) + L2(Pw)), 1)
    le('4  Step 2: 4/5 (|v|^2 + |w|^2) <= |u|^2', .8 * (L2(v) + L2(w)), L2(u))
    # Step 3, with any matrices m, m2 in the place of Lambda_i v, Lambda_i w
    m, m2 = gauss(2, 2*k)
    m2 = scale * m2
    u, a, b = P(m) + xx @ P(m2), move(m) - m, move(m2) - m2
    eq("4  Step 3: s_i u - u = Pa + x'Pb", (move(u) - u) / L(u), (P(a) + xx @ P(b)) / L(u))
    le('4  Step 3: |s_i u - u|^2 <= |a|^2 + |b|^2', L2(move(u) - u), L2(a) + L2(b))


# ==================================================================== Section 6 and Detail D
def test_score(d):
    X, X2, D, D2, u = full(d), full(d), full(d), full(d), unitary(d)
    t = rng.random()
    P, R = [t, 1 - t], rotate(D)
    a, v = pieces(X)
    eq('6  the score does not depend on a rotation', score(X, R), score(X, D))
    eq('6  (a)', score(u @ X @ star(u), u @ R @ star(u)), score(X, D))
    eq('6  (b) m_X(Z) + m_Z(X) = 1', score(X, D) + score(D, X), 1)
    eq('6  (b) m_X(X) = 1/2', score(X, X), .5)
    le('6  (c) average score <= score of a mixture as Z', t * score(X, D) + (1-t) * score(X, D2), score(X, mixture([D, D2], P)))
    le('6  (c) score with a mixture as X <= average score', score(mixture([X, X2], P), D), t * score(X, D) + (1-t) * score(X2, D))
    Z = gauss(2, d)
    Z = Z / max(1, size(Z))
    Z2 = Z + gauss(2, d) * 10.**-rng.integers(0, 5) / d
    Z2 = Z2 / max(1, size(Z2))
    le("6  (d) |m_X(Z) - m_X(Z')| <= 2|Z - Z'|", abs(score(X, Z) - score(X, Z2)), 2 * size(Z - Z2))
    # (e): parts Z_h chosen at random, or all members that are not much larger than v_h
    L = R if rng.random() < .5 else pieces(D)[1]
    bound = 10.**rng.uniform(-2, 1)
    kappa, right = 0., 0.
    for ah, vh in zip(a, v):
        part = L[rng.random(len(L)) < .5] if L is R else L[np.sum(np.abs(L)**2, (1, 2)) / d <= bound * ah]
        if len(part):
            kappa = max(kappa, np.linalg.eigvalsh(Sigma(part))[-1] / ah)
            right += size2(part @ vh)
    le('6  (e) finely cut parts are expensive', right / (1 + kappa), score(X, D))
    if d > 3:
        return
    C, U = Sigma(Z), Z.reshape(len(Z), -1).T
    best = np.array([right_by(vh) @ C @ np.linalg.inv(C + ah * np.eye(d*d)) for ah, vh in zip(a, v)])
    other = .1 * (rng.normal(size=best.shape) + 1j * rng.normal(size=best.shape))
    more = sum(np.sum(np.abs(B @ U)**2) / d + ah * np.sum(np.abs(B)**2) for B, ah in zip(other, a))
    eq('6  (guess) = (fit): the rules of Detail D cost the score', cost(best, a, v, Z), score(X, Z))
    eq('6  other rules cost more, by a sum of squares', cost(best + other, a, v, Z), score(X, Z) + more)
    Gamma = np.array([right_by(vh) for vh in v]) - best
    Theta = np.einsum('hba,hbc->ac', Gamma.conj(), Gamma)
    GZ, TZ = np.sum(np.abs(Gamma @ U)**2) / d, np.sum(np.abs(Theta @ U)**2) / d
    le('D  |Theta Z| <= |Gamma Z|', TZ**.5, GZ**.5)
    le('D  |Gamma Z| <= |Z|', GZ**.5, size(Z))


def test_equal_pieces():                               # products of Pauli matrices: perpendicular, m = m^*, m^2 = 1
    pauli = np.array([np.eye(2), SX, SZ, [[0, -1j], [1j, 0]]])
    both = np.array([np.kron(m, m2) for m in pauli for m2 in pauli])
    D, D2 = rng.integers(1, 17, 2)
    X, Z = both[rng.permutation(16)[:D]] / D**.5, both[rng.permutation(16)[:D2]] / D2**.5
    eq("6  D and D' equal pieces: the score is D'/(D+D')", score(X, Z), D2 / (D + D2))


# ==================================================================== Section 7
def rows(a, v):
    """all products v_l v_j v_i; the probability of the row l,j,i,h; is it good?; do a_i <= a_h and a_j <= a_l hold?"""
    d, K, tol = v.shape[-1], len(a), 1 + 1e-9
    y3 = product(v, v, v)
    al, aj, ai = [m.reshape(-1) for m in np.meshgrid(a, a, a, indexing='ij')]
    prob = np.array([np.sum(np.abs(y3 @ vh)**2, (1, 2)) / d for vh in v])
    good = np.array([(al <= ah * tol) | (aj <= ah * tol) | (ai <= ah * tol) for ah in a])
    both = np.array([(ai <= ah * tol) & (aj <= al * tol) for ah in a])
    return y3, prob, good, both


def test_step_1(d):
    Y = full(d)
    a, v = pieces(Y)
    if len(a) > 9:
        return
    _, prob, good, both = rows(a, v)
    eq('7  Step 1: the probabilities add up to 1', prob.sum(), 1)
    le('7  Step 1: 1/4 <= P(a_i <= a_h and a_j <= a_l)', .25, np.sum(prob * both))
    le('7  Step 1: 5/8 <= P(good)', 5/8, np.sum(prob * good))
    # a hundred switches that commute with Y, without errors: they cut every piece of Y^6 into 100 equal ones
    C = Sigma(np.eye(d)[None])
    le('7  Prop. 7, 100 switches: 5/8 - 2/100 <= m_Y(YYYQYYY)', 5/8 - .02, score_from(a, v, Sigma_H(v, C), thinner=100.))


def test_switches(N, k0, noise):
    d = 2**N * k0
    ws = [np.kron(on_factors(SZ, [i], N), np.eye(k0)) for i in range(N)]
    xs = []
    for i in range(N):                                 # a switch that need not commute with Y
        t = np.zeros((d, d), complex)
        for j in range(2**N):
            t[j*k0:(j+1)*k0, j*k0:(j+1)*k0] = unitary(k0)
        t = turn(d, noise) @ t
        xs.append(t @ np.kron(on_factors(SX, [i], N), np.eye(k0)) @ star(t))
    t = turn(d, noise)
    Y = t @ full(d, ws) @ star(t)
    a, v = pieces(Y)
    if len(a) > 8:
        return
    eps = max([size(w @ v @ w - v) for w in ws] +
              [size((w @ q @ w + (1 if i == j else -1) * q)[None]) for i, w in enumerate(ws) for j, q in enumerate(xs)])
    kind = 'exact switches' if noise == 0 else 'disturbed switches'
    m = score_from(a, v, Sigma_H(v, Sigma(np.array(xs) / N**.5)))
    y3, prob, good, _ = rows(a, v)
    le('7  Prop. 7, %s: 5/8 - 2/N - 16N eps <= m_Y(H)' % kind, 5/8 - 2/N - 16*N*eps, m)
    le('7  end of the proof, %s: P(good)/(1+3/N) - 16N eps <= m_Y(H)' % kind, np.sum(prob * good) / (1 + 3/N) - 16*N*eps, m)
    if d > 8:
        return
    # Step 2: P_alpha as a matrix, and the part H'_h
    one = np.eye(d*d)
    Ps = [(one + np.kron(w, w.T)) / 2 for w in ws]
    ask = []
    for b in range(N):                                 # P_1 ... P_{b-1} (1 - P_b)
        M = one - Ps[b]
        for P in reversed(Ps[:b]):
            M = P @ M
        ask.append(M)
    change = 0.
    for b in range(N):
        C = Sigma_H(v, Sigma(xs[b][None])) / N
        change += np.trace((one - ask[b]) @ C @ star(one - ask[b])).real
    if noise == 0:
        eq("7  Step 2: H' = H for exact switches", max(change, 0), 0)
    else:
        le("7  Step 2: |H - H'| <= 4N eps", max(change, 0)**.5, 4 * N * eps)
    for h in range(len(a)):
        if not good[h].any():
            continue
        part, sum_ = Sigma(y3[good[h]]), 0
        for b in range(N):
            C = times_left(xs[b][None], part) / N
            for _ in range(3):
                C = times_left(v, C)
            sum_ = sum_ + ask[b] @ C @ star(ask[b])
        le("7  (fine): sum |<u',r>|^2 <= (3/N) a_h |r|^2", np.linalg.eigvalsh((sum_ + star(sum_)) / 2)[-1], 3 / N * a[h])


# ==================================================================== Section 8
def test_game(d):
    s = reflection(d)                                  # in the place of sigma
    f = lambda X, Z: score(X, s @ Z @ s) - .5
    X, Zs = full(d), [full(d) for _ in range(3)]
    eq('8  Lemma 8: the game is fair', f(X, Zs[0]), -f(Zs[0], X))
    eq('8  Lemma 8: f(X,X) = 0', f(X, X), 0)
    mu = np.array([max(0, f(X, Z)) for Z in Zs])
    if mu.sum() < 1e-6:
        return
    X1 = mixture(Zs, mu / mu.sum())
    f1_ = np.array([f(X1, Z) for Z in Zs])
    le("8  Lemma 8: sum mu_j m_X'(sigma Z_j) <= 1/2 sum mu_j", np.sum(mu * (f1_ + .5)), .5 * mu.sum())
    t = 10.**-rng.uniform(0, 3)
    new = np.array([max(0, f(mixture([X1, X], [t, 1 - t]), Z)) for Z in Zs])
    le('8  Lemma 8: the new sum of squares', np.sum(new**2), np.sum(((1 - t) * mu + t * f1_)**2))


def test_view(d):
    n = int(rng.integers(2, 5))
    X = full(d)
    copies = [g @ X @ g for g in [reflection(d) for _ in range(n)]]
    Y, Y1 = mixture(copies), mixture([0 * X] + copies[1:]) * (n / (n-1))**.5
    eq('8  leaving one room out changes Y by (2 - 2 sqrt(1-1/n))^(1/2)', size(Y - Y1), (2 - 2 * (1 - 1/n)**.5)**.5)
    Y1 = mixture([(1 - r) * A + r * B for r, A, B in [(rng.choice([1, .1]), A, u @ A @ u) for A in copies for u in [reflection(d)]]])
    Q = Sigma(np.array([reflection(d) for _ in range(2)]) / 2**.5)
    both, one, two = Sigma_H(Y, Q, Y1), Sigma_H(Y, Q), Sigma_H(Y1, Q)
    gap = np.trace(one).real + np.trace(two).real - 2 * np.trace(both).real
    if size(Y - Y1) > 1e-3:                            # smaller gaps drown in rounding
        le("8  |H(Y) - H(Y')| <= 6|Y - Y'|", max(gap, 0)**.5, 6 * size(Y - Y1))


def test_constants():
    ell, K = max(len(word_infinity(k)) for k in range(10)), 1450
    eq('N  K = (12^2 + 1) * 10 = 1450', (ell**2 + 1) * len(S), K)
    eq('N  Section 4: n = 6 K = 8700', 6 * K, 8700)
    le('N  Section 4: 1/6 < 1/4 * 7/10', 1/6, 1/4 * 7/10)
    le('N  Section 4: 9/10 <= (19/20)^2', 9/10, (19/20)**2)
    le('N  Section 4: 4/5 < 9/10', 4/5, 9/10)
    eq('N  Section 4: 7/10 = 7/8 * 4/5', 7/10, 7/8 * 4/5)
    le('N  Section 4: 7/8 < 9/10', 7/8, 9/10)
    eta, n = 1e-6, 1.5e11
    le('N  Section 8: 100 K / eta <= 1.5e11', 100 * K / eta, n)
    le('N  Section 8: 36 K / (eta n) <= 0.36', 36 * K / (eta * (100 * K / eta)), .36)
    le('N  Section 8: sqrt(2/n) <= sqrt(eta)', (2 / n)**.5, eta**.5)
    le('N  Section 8: 6 * 3 sqrt(eta) < 0.02', 18 * eta**.5, .02)
    le('N  Section 8: 0.6 < 5/8 - 2/100 - 1600/10^6', .6, 5/8 - 2/100 - 16 * 100 * eta)
    le('N  Section 8: 1/2 < 0.6 - 0.04', .5, .6 - .04)


# ==================================================================== the pages that quote the numbers
def test_pages():
    here = Path(__file__).resolve().parent
    root, version = here.parent.parent, re.search(r'\(version (\d+)\)', __doc__).group(1)
    proof = 'research/lamp-rooms-group-has-no-matrix-imitation-proof.md'
    if not (root / proof).is_file():
        print('The pages were not looked at: this copy of the script stands outside the repository.')
        return
    K = (12**2 + 1) * 10
    n = 6 * K
    for page, words in [('notes/short-proof/lamps.tex', ['Let $n\\ge6K$', '$K=%d$' % K, '$n=%d$' % n]),
                        ('notes/short-proof/README.md', ['The paper, version %s:' % version]),
                        (proof, ['(version %s,' % version, '`n >= 6K`', '`K = %d`' % K, '%d rooms' % n])]:
        text = (root / page).read_text()
        for w in words:
            note('P  %s has: %s' % (page.split('/')[-1][:40], w), '=', w not in text)
    # 145000 was the number of rooms up to version 12: it may stand only next to the present number or an old version
    old, right = re.compile(r'(?<!\d)145[ ,]?000(?!\d)'), re.compile(r'(?<!\d)8,?700(?!\d)|[Vv]ersion 1[12]\b')
    for page in [proof, 'README.md', 'notes/ga-overview.md', 'notes/short-proof/README.md', 'notes/short-proof/lean.md']:
        lines = (root / page).read_text().splitlines()
        note('P  no 145000 as the present number: ' + page[-40:], '=', any(old.search(x) and not right.search(x) for x in lines))


test_hotel()
test_constants()
test_pages()
for _ in range(ROUNDS):
    for d in (1, 2, 3, 4, 5):
        test_lists(d)
        test_score(d)
    for _ in range(5):
        test_step_1_of_counting()
        test_doubling()
        test_equal_pieces()
    for d in (1, 2, 3):
        test_step_1(d)
        test_game(d)
    test_view(2)
    test_view(3)
    test_copies_are_free(2)
    for noise in (0, 1e-4, 1e-3):
        for N, k0 in [(2, 1), (3, 1), (2, 2)]:
            test_switches(N, k0, noise)
for _ in range(max(1, ROUNDS // 5)):                   # larger matrices, fewer rounds
    test_copies_are_free(3)
    for noise in (0, 1e-4):
        test_switches(4, 1, noise)
        test_switches(3, 2, noise)

bad = 0
print('These are tests on examples, not a proof.  Number: section of the paper; letter: detail; N: a number in the text.')
print('%-78s %6s %4s %10s' % ('statement', 'tests', '', 'worst'))
for name, (kind, worst, tests) in table.items():
    ok = worst < 1e-7 if kind == '=' else worst <= 1 + 1e-7
    bad += not ok
    print('%-78s %6d %4s %10.3g  %s' % (name, tests, kind, worst, 'ok' if ok else 'FAILS'))
print('all %d statements passed' % len(table) if not bad else '%d of %d statements FAILED' % (bad, len(table)))
sys.exit(bool(bad))
