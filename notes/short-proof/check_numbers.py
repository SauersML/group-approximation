"""THESE ARE TESTS ON EXAMPLES. THEY ARE NOT A PROOF, and they do not replace one.

check_numbers.py tests statements of "A group that finite matrices cannot imitate" (version 14) on random examples.
Needs only numpy.  Run: python3 check_numbers.py [rounds]    (10 rounds by default)

Section 1 and Detail A are tested by letting the moves act on random states of the hotel; there is no rounding there.
Everything else uses random d x d matrices with small d, and floating point numbers.
Not tested: what is said about every model of G (there is none), so neither Lemma 4 in general nor the theorems.
Proposition 7 is tested as it stands, with five checks, only on a few lists; its steps are tested with one and two checks.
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
        same('1  (4) x_j x_k = x_k x_j', do(xj, xk), do(xk, xj))
        I = [i for i in range(1, 7) if random.random() < .5]
        xI = do(*[do(p(i), x, p(i)) for i in I])
        same('8  a check notices a pattern exactly if its switch is in it', do(zk, xI), do(c, xI, zk) if k in I else do(xI, zk))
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
    A = (X + s @ X @ s) / 2
    le('5  an average of full lists is bounded', max(np.linalg.eigvalsh(total(m))[-1] for m in (A, star(A))), 1)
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
            le('3  (forget): |(1-g) L_i v| <= eps |v|', length(w - g @ w), theta * length(Z))
    for s in (SZ, SX):
        u = Z - act(s, everywhere) @ Z
        vs = [Z - act(s, [i]) @ Z for i in range(n)]
        ys = [L @ vi for L, vi in zip(Lam, vs)]
        G = max(map(length, vs + [u]))
        le('3  sum |y_i|^2 <= |v_oo|^2 + 2 n^2 eps (gamma E)^2', sum(length(y)**2 for y in ys), length(u)**2 + 2*n*n * theta * G**2)


# ==================================================================== Section 4, Steps 1 to 3
def test_step_1_of_counting():                         # eigenvalues >= 0 with average 1/12 (lambda = 1): how many are > 1/3?
    D = int(rng.integers(1, 80))
    if rng.random() < .5:                              # as many as possible just above 1/3, the rest 0
        k = int(D / 12 / .3333334)
        t = np.array([.3333334] * k + [0.] * (D - k))
    else:
        t = rng.random(D)**rng.choice([1, 3, 9])
        t = t * D / 12 / t.sum()
    le('4  Step 1: average <= 1/12, then at most D/4 eigenvalues are > 1/3', np.sum(t > 1/3), D / 4)


def test_doubling():
    k = 2 * int(rng.integers(1, 4))                    # the space is C^2 (room k) times C^k (room i and the rest)
    L2 = lambda y: size2(y[None])
    L = lambda y: L2(y)**.5
    g = unitary(2*k)                                   # everything is seen in a random basis
    see = lambda m: g @ m @ star(g)
    zz = see(np.kron(SZ, np.eye(k)))                   # the check z_k
    xx = see(np.kron(SX, np.eye(k)))                   # the switch x_k; the check carries it to -xx
    s = see(np.kron(np.eye(2), reflection(k)))         # s_i: it commutes with both
    calm = lambda m: (m + zz @ m @ zz) / 2
    move = lambda m: s @ m @ s
    unit = lambda m: m / L(m)
    ip = lambda y, y2: np.trace(star(y) @ y2) / len(y)
    lv, lw = 1., 10.**rng.uniform(-1, 1)               # the lengths of v and w
    # a = Lambda_i v: at least 9/10 as long as v and at most as long, and the check moves it by at most |v|/20
    # (we need no more of v than its length; for v we may take a multiple of a)
    ta, tb, ra, rb = [rng.choice([lo, 1, rng.uniform(lo, 1)]) for lo in (.9, .9, 0, 0)]
    m, m2 = gauss(2, 2*k)
    Ca, Wa = unit(calm(m)), unit(m - calm(m))
    if rng.random() < .5:                              # the worst case: x_k b is turned towards a
        Cb, Wb = -xx @ Wa, -xx @ Ca
    else:
        Cb, Wb = unit(calm(m2)), unit(m2 - calm(m2))
    a = lv * ((ta**2 - (ra/40)**2)**.5 * Ca + ra/40 * Wa)
    b = lw * ((tb**2 - (rb/40)**2)**.5 * Cb + rb/40 * Wb)
    for name, y, ly in (('a', a, lv), ('b', b, lw)):
        if L(zz @ y @ zz - y) > ly / 20 * (1 + 1e-9) or not .9 * (1 - 1e-9) <= L(y) / ly <= 1 + 1e-9:
            raise SystemExit('bad example in test_doubling: ' + name)
    le('4  Step 2: |<a, x_k b>| <= 1/20 |v||w|', abs(ip(a, xx @ b)), lv * lw / 20)
    u = a + xx @ b
    le('4  Step 2: |a|^2 + |b|^2 - 2|<a, x_k b>| <= |u|^2', L2(a) + L2(b) - 2 * abs(ip(a, xx @ b)), L2(u))
    le('4  Step 2: 3/4 (|v|^2 + |w|^2) <= |u|^2', .75 * (lv**2 + lw**2), L2(u))
    eq('4  Step 3: s_i u - u = (s_i a - a) + x_k (s_i b - b)', (move(u) - u) / L(u), (move(a) - a + xx @ (move(b) - b)) / L(u))
    le('4  Step 3: |s_i u - u|^2 <= 2|s_i a - a|^2 + 2|s_i b - b|^2', L2(move(u) - u), 2 * L2(move(a) - a) + 2 * L2(move(b) - b))
    lam = 3 * max(L2(move(a) - a) / lv**2, L2(move(b) - b) / lw**2)
    le('4  Step 3: E_i(u)^2 <= 8/9 lambda |u|^2', L2(move(u) - u), 8/9 * lam * L2(u))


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
    le("6  (d) |m_X(Z) - m_X(Z')| <= 6 sqrt|Z - Z'|", abs(score(X, Z) - score(X, Z2)), 6 * size(Z - Z2)**.5)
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
    eq('6  (guess) = (fit): the best rules cost the score', cost(best, a, v, Z), score(X, Z))
    eq('6  other rules cost more, by a sum of squares', cost(best + other, a, v, Z), score(X, Z) + more)
    test_detail_D(a, v, Z, Z2, best, True)
    test_detail_D(a, v, Z, Z2, best + 10.**rng.integers(0, 4) * other, False)


def test_detail_D(a, v, Z, Z2, rules, best):
    """calm and wild directions, for any rules; for the best ones also the last line"""
    d, delta = Z.shape[-1], size(Z - Z2)
    wrong = np.array([right_by(vh) for vh in v]) - rules
    e, V = np.linalg.eigh(np.einsum('hba,hbc->ac', wrong.conj(), wrong))
    calm = (V * (e <= 1 / delta)) @ star(V)
    new = rules @ calm
    err = lambda B, W: (sum(np.sum(np.abs((Bh - right_by(vh)) @ W.reshape(len(W), -1).T)**2) for Bh, vh in zip(B, v)) / d)**.5
    price = lambda B: sum(ah * np.sum(np.abs(Bh)**2) for ah, Bh in zip(a, B))
    rho, nu = err(rules, Z), 2 * delta**.5 + delta
    le('D  the new rules are not larger', price(new), price(rules))
    le('D  err(Z) <= (1 + sqrt(delta)) rho', err(new, Z), (1 + delta**.5) * rho)
    le("D  err(Z' - Z) <= sqrt(delta) + delta", err(new, Z2 - Z), delta**.5 + delta)
    if best:
        le("D  cost(B', Z') <= m_X(Z) + 2 nu + nu^2", cost(new, a, v, Z2), cost(rules, a, v, Z) + 2 * nu + nu**2)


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
    # 32 patterns without errors, all commuting with Y: they cut every piece of Y^6 into 32 equal ones
    C = Sigma(np.eye(d)[None])
    le('7  Prop. 7, 32 patterns that commute with Y: 4/7 <= m_Y(H)', 4/7, score_from(a, v, Sigma_H(v, C), thinner=32.))


def test_products(d):
    Y, Z = bounded(2, d), bounded(3, d)
    Y2, Z2 = [L + 10.**-rng.integers(0, 4) * (gauss(len(L), d) / d) for L in (Y, Z)]
    Y2, Z2 = [L / max(1, *[np.linalg.eigvalsh(total(m))[-1] for m in (L, star(L))])**.5 for L in (Y2, Z2)]
    le("7  products of bounded lists: |YZ - Y'Z'| <= |Y - Y'| + |Z - Z'|",
       size(product(Y, Z) - product(Y2, Z2)), size(Y - Y2) + size(Z - Z2))
    P = product(Y2, Z2)
    le('7  a product of bounded lists is bounded', max(np.linalg.eigvalsh(total(m))[-1] for m in (P, star(P))), 1)
    Y, Z = full(d), full(d)
    eq('7  a product of full lists is full', [total(product(Y, Z)), total(star(product(Y, Z)))], [np.eye(d)] * 2)


def test_patterns(k, noise, most=7):
    """k checks and the 2^k patterns of k switches; the paper has k = 5, and says that the same proof works for every k"""
    N = d = 2**k
    ws = [on_factors(SZ, [i], k) for i in range(k)]
    xs, sets = [], []
    for b in range(N):                                 # the patterns need not be self-adjoint, commute, or commute with Y
        I = [i for i in range(k) if b >> i & 1]
        t = turn(d, noise) @ np.diag(np.exp(6.3j * rng.random(d)))
        xs.append(t @ (on_factors(SX, I, k) if I else np.eye(d)))
        sets.append(I)
    a = range(most + 1)
    while len(a) > most:                               # short lists only, to save time
        t = turn(d, noise)
        a, v = pieces(t @ full(d, ws) @ star(t))
    eps = max([size(w @ v @ w - v) for w in ws] +
              [size((w @ q @ w + (1 if i in I else -1) * q)[None]) for i, w in enumerate(ws) for q, I in zip(xs, sets)])
    kind = 'exact' if noise == 0 else 'disturbed'
    m = score_from(a, v, Sigma_H(v, Sigma(np.array(xs) / N**.5)))
    if k == 5:
        if eps > 1/1000:
            raise SystemExit('bad example in test_patterns: the errors are too large')
        le('7  Prop. 7, five checks, %s: 4/7 - 30 sqrt(eps) <= m_Y(H)' % kind, 4/7 - 30 * eps**.5, m)
        return
    y3, prob, good, _ = rows(a, v)
    far = 3.5 * k * eps                                # the bound for |H - H'|
    le("7  Prop. 7 with %d checks, %s" % (k, kind), (np.sum(prob * good) - 2 * far) / (1 + 3/N) - 6 * far**.5, m)
    if d > 4:
        return
    one, asked = np.eye(d*d), []
    for I in sets:                                     # u' = P_1 ... P_k u for the members u with the pattern x_I
        A = one
        for i, w in enumerate(ws):
            A = A @ (one + (-1 if i in I else 1) * np.kron(w, w.T)) / 2
        asked.append(A)
    r = gauss(1, d)[0].reshape(-1)
    eq('7  (parts): sum |r_I|^2 = |r|^2', sum(np.sum(np.abs(star(A) @ r)**2) for A in asked) / np.sum(np.abs(r)**2), 1)
    change = 0.
    for A, q in zip(asked, xs):
        change += np.trace((one - A) @ Sigma_H(v, Sigma(q[None])) @ star(one - A)).real / N
    change = max(change, 0)**.5
    if noise == 0:
        eq("7  Step 3: H' = H without errors", change**2, 0)
    else:
        le("7  Step 3: |H - H'| <= 7/2 eps for each check", change, far)
    sum0 = sum1 = 0.
    for h in range(len(a)):
        if not good[h].any():
            continue
        part, C0, C1 = Sigma(y3[good[h]]), 0, 0
        for A, q in zip(asked, xs):
            C = times_left(q[None], part) / N
            for _ in range(3):
                C = times_left(v, C)
            C0, C1 = C0 + C, C1 + A @ C @ star(A)
        le("7  (fine) for H': sum |<u',r>|^2 <= 3/(number of patterns) a_h |r|^2", np.linalg.eigvalsh((C1 + star(C1)) / 2)[-1], 3 / N * a[h])
        T = right_by(v[h])
        sum0 += np.trace(T @ C0 @ star(T)).real
        sum1 += np.trace(T @ C1 @ star(T)).real
    eq('7  (goodsum): the sum of |u v_h|^2 over good rows is P(good)', sum0, np.sum(prob * good))
    if noise:
        le("7  Step 4: with u' for u this sum changes by at most 2|H - H'|", abs(sum0 - sum1), 2 * change)


# ==================================================================== Section 8 and Detail E
def test_game(d):
    s = reflection(d)                                  # in the place of sigma
    f = lambda X, Z: score(X, s @ Z @ s) - .5
    Zs, q = [full(d) for _ in range(3)], rng.random(3)
    q, A = q / q.sum(), np.array([[f(X, Z) for Z in Zs] for X in Zs])
    eq('8  Lemma 8, Step 1: f(Z,X) = -f(X,Z)', A, -A.T)
    X = mixture(Zs, q)
    for j in range(3):
        le('8  Lemma 8, Step 2: f(X,Z_j) <= sum q_i a_ij  (1/2 added)', f(X, Zs[j]) + .5, q @ A[:, j] + .5)


def test_fair_game():                                  # the step of Detail E, done 200 times with the best t for its bound
    k, steps = int(rng.integers(2, 7)), 200
    A = rng.normal(size=(k, k)) * 10.**rng.uniform(-1, 1)
    A, q = A - A.T, rng.dirichlet(np.ones(k))
    gain = lambda q: np.maximum(0, q @ A)
    for _ in range(steps):
        mu = gain(q)
        Phi = np.sum(mu**2)
        if Phi < 1e-9 * np.max(A)**2:
            break
        q1 = mu / mu.sum()
        eq("E  (neutral): sum b'_j mu_j = 0", (q1 @ A) @ mu / Phi**.5 / np.max(A), 0)
        more = np.sum((q1 @ A)**2)
        t = Phi / (Phi + more)
        q = (1 - t) * q + t * q1
        le("E  the new sum of squares <= Phi - 2t Phi + t^2 (Phi + sum b'_j^2)", np.sum(gain(q)**2), Phi - 2*t*Phi + t*t*(Phi + more))
    # these bounds give Phi <= k max a_ij^2 / (number of steps), so the least Phi is 0
    le('E  after 200 steps the sum of squares is as small as it must be', np.sum(gain(q)**2), k * np.max(A)**2 / steps)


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
    n = 20000
    le('N  Section 4: 12 K < n = 20000', 12 * K, n - 1)
    eq('N  Section 4: 1/12 = 1/4 * 1/3', 1/12, 1/4 * 1/3)
    eq('N  Section 4: (9/10)^2 - 1/20 = 76/100', (9/10)**2 - 1/20, 76/100)
    le('N  Section 4: 3/4 < 76/100', 3/4, 76/100)
    eq('N  Section 4: 2/3 * 4/3 = 8/9', 2/3 * 4/3, 8/9)
    le('N  Section 4: 8/9 < 9/10', 8/9, 9/10)
    eq('N  Section 7: 5/8 / (1 + 3/32) = 4/7', 5/8 / (1 + 3/32), 4/7)
    le('N  Section 7: three switches are not enough: 5/8 / (1 + 3/8) < 1/2', 5/8 / (1 + 3/8), 1/2)
    le('N  Section 7: four are only just enough: 1/2 < 5/8 / (1 + 3/16)', 1/2, 5/8 / (1 + 3/16))
    le('N  Section 7: 5 * 7/2 <= 20', 5 * 7/2, 20)
    le('N  Section 7: 6 sqrt(20) < 27', 6 * 20**.5, 27)
    le('N  Section 7: 40 eps <= 2 sqrt(eps) for eps = 1/1000', 40 / 1000, 2 / 1000**.5)
    eta, n = 1e-10, 8e22
    le('N  Section 8: 36 K < eta n for n = 8 * 10^22', 36 * K, eta * n * (1 - 1e-9))
    le('N  Section 8: sqrt(2/n) <= eta/20', (2 / n)**.5, eta / 20)
    le('N  Section 8: 6 * (eta/20 + eta/20) < eta', 6 * (eta/20 + eta/20), eta)
    eq('N  Section 8: 2 sqrt(eta) = 2 * 10^-5', 2 * eta**.5 / 2e-5, 1)
    le('N  Section 8: 6 sqrt(2 sqrt(eta)) < 0.03', 6 * (2 * eta**.5)**.5, .03)
    le('N  Section 8: 0.57 < 4/7 - 30 sqrt(eta)', .57, 4/7 - 30 * eta**.5)
    le('N  Section 8: 1/2 < 0.57 - 0.03', .5, .57 - .03)
    le('N  Detail D: 13/6 * 85/36 < 6', 13/6 * 85/36, 6)


# ==================================================================== the pages that quote the numbers
def test_pages():
    here = Path(__file__).resolve().parent
    root, version = here.parent.parent, re.search(r'\(version (\d+)\)', __doc__).group(1)
    proof = 'research/lamp-rooms-group-has-no-matrix-imitation-proof.md'
    if not (root / proof).is_file():
        print('The pages were not looked at: this copy of the script stands outside the repository.')
        return
    number = r'20(?:000|,000| 000|\\,000)(?!\d)'       # 20000, however it is written
    plain = re.escape
    for page, words in [('notes/short-proof/lamps.tex', [plain('n>12K'), plain('K=1450'), 'n=' + number, plain(r'n=8\cdot10^{22}'), plain(r'\eta=\epsilon=10^{-10}'),
                                                         plain(r'm_Y(H)\ \ge\ \tfrac47-30\sqrt\epsilon'), plain(r'\le6\sqrt{\abs{Z-Z')]),
                        ('notes/short-proof/README.md', [plain('The paper, version %s:' % version)]),
                        (proof, [plain('(version %s,' % version), plain('`n > 12K`'), plain('`K = 1450`'), number + ' rooms'])]:
        text = (root / page).read_text()
        for w in words:
            note('P  %s has: %s' % (page.split('/')[-1][:30], re.sub(r'\\(.)', r'\1', w) if number not in w else '20000'), '=', not re.search(w, text))
    # The first proof had 8700 rooms in version 13 and 145000 up to version 12. The old numbers may stand only next to
    # the present one, to the name of an old version, or to the Lean proof, which follows version 13. The page lean.md is about version 13.
    for old, right, pages in [(r'(?<!\d)145[ ,]?000(?!\d)', r'8,?700(?!\d)|[Vv]ersion 1[12]\b', [proof, 'README.md', 'notes/ga-overview.md', 'notes/short-proof/README.md', 'notes/short-proof/lean.md']),
                              (r'(?<!\d)8,?700(?!\d)', number + r'|[Vv]ersion 13\b|Lean', [proof, 'README.md', 'notes/ga-overview.md', 'notes/short-proof/README.md'])]:
        for page in pages:
            lines = (root / page).read_text().splitlines()
            note('P  no %s as the present number: %s' % ('145000' if '145' in old else '8700', page[-34:]), '=',
                 any(re.search(old, line) and not re.search(right, line) for line in lines))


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
        test_fair_game()
    for d in (1, 2, 3):
        test_step_1(d)
        test_products(d)
        test_game(d)
    test_view(2)
    test_view(3)
    test_copies_are_free(2)
    for noise in (0, 1e-7, 1e-4, 1e-2):
        for k in (1, 2, 2):
            test_patterns(k, noise)
for _ in range(max(1, ROUNDS // 5)):                   # larger matrices, fewer rounds
    test_copies_are_free(3)
    for noise in (0, 1e-6):
        test_patterns(3, noise)
        test_patterns(5, noise, 5)

bad = 0
print('These are tests on examples, not a proof.  Number: section of the paper; letter: detail; N: a number in the text.')
print('%-78s %6s %4s %10s' % ('statement', 'tests', '', 'worst'))
for name, (kind, worst, tests) in table.items():
    ok = worst < 1e-7 if kind == '=' else worst <= 1 + 1e-7
    bad += not ok
    print('%-78s %6d %4s %10.3g  %s' % (name, tests, kind, worst, 'ok' if ok else 'FAILS'))
print('all %d statements passed' % len(table) if not bad else '%d of %d statements FAILED' % (bad, len(table)))
sys.exit(bool(bad))
