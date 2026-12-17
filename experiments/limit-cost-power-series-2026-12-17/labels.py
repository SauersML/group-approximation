"""The coefficients of H as functions of real block sizes.

f(T) = coefficient of prod x_t in H for a set T of labelled blocks of sizes a_t.
(1) random sizes: is f >= 0?   (2) formulas for |T| = 3, 4 with sympy.
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations

import sympy as sp


def solver(size, half=F(1, 2), simp=lambda v: v):
    memo = {}

    def subsets(U):
        U = list(U)
        for r in range(1, len(U)):
            for A in combinations(U, r):
                yield frozenset(A), frozenset(U) - frozenset(A)

    def s(b):
        return sum(size[t] for t in b)

    def f(T):  # T: frozenset of frozensets of labels
        if T in memo:
            return memo[T]
        n, tot = len(T), 0
        assert n >= 2
        for i in T:
            for A, B in subsets(T - {i}):
                tot += half * s(i) * f(A | {i}) * f(B | {i})
        for i, j in combinations(T, 2):
            U, k = T - {i, j}, i | j
            a, b, c = s(i), s(j), s(k)
            if not U:
                q = 4 / c ** 2
            else:
                q = 4 / (a * b * c) * ((a * a + a * b + b * b) * f(U | {k}) - a * a * f(U | {i}) - b * b * f(U | {j}))
                for A, B in subsets(U):
                    fk = f(B | {k})
                    q += f(A | {i}) * f(B | {j}) + f(A | {j}) * f(B | {i}) + f(A | {k}) * fk
                    q -= 2 * (f(A | {i}) + f(A | {j})) * fk
            tot += half * a * b * q
        memo[T] = simp(tot / (2 * n - 1))
        return memo[T]

    return f


def value(sizes):
    f = solver(dict(enumerate(sizes)))
    return f(frozenset(frozenset([i]) for i in range(len(sizes))))


if sys.argv[1] == "random":
    print("x_1^n check", [str(value([F(1)] * n)) for n in range(2, 6)])
    random.seed(5)
    for n, N in ((3, 3000), (4, 1500), (5, 300), (6, 40), (7, 5)):
        bad = 0
        worst = None
        for _ in range(N):
            m = random.choice((1, 3, 8))
            a = [F(max(1, int(1000 * 2 ** random.uniform(-m, m)))) for _ in range(n)]
            v = value(a)
            r = float(v) / float(max(a)) ** (n - 2)
            if v < 0:
                bad += 1
            if worst is None or r < worst[0]:
                worst = (r, [float(t / max(a)) for t in a])
        print("n", n, "tested", N, "negative", bad, "smallest/scale", worst, flush=True)
else:
    n = int(sys.argv[2])
    A = sp.symbols("a b c d")[:n]
    f = solver(dict(enumerate(A)), sp.Rational(1, 2), sp.factor)
    v = f(frozenset(frozenset([i]) for i in range(n)))
    num, den = sp.fraction(sp.factor(v))
    P = sp.Poly(sp.expand(num), *A)
    print("n", n, "denominator", sp.factor(den))
    cs = P.coeffs()
    print("numerator terms", len(cs), "positive", sum(1 for c in cs if c > 0), "negative", sum(1 for c in cs if c < 0))
    if len(cs) < 80:
        for m, c in P.terms():
            print("  ", m, c)
