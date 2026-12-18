"""three_cycles_check.py : independent checks of three_cycles.c, with fractions and sums over all signs and spins.
1. 2^61-1 and 2^61-31 are primes (Miller-Rabin with the bases that suffice below 2^64).
2. At random rational strengths: E Zhat g^2 - E g^2, summed over all signs and spins, equals P/(8 prod Zhat_f^2) with P from its definition
   by the 8 classes; and it is >= 0."""
import random
from fractions import Fraction as F
from itertools import product

G = [[(0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], [(2, 0), (2, 3), (2, 4), (2, 1), (0, 3), (3, 4), (4, 1)],
     [(0, 2), (0, 3), (2, 4), (3, 5), (4, 1), (2, 3), (1, 5), (4, 5)],
     [(0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
     [(0, 4), (0, 5), (2, 4), (2, 1), (3, 4), (2, 5), (3, 1), (3, 5)]]


def prime(n):
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


print("primes:", prime(2**61 - 1), prime(2**61 - 31))
random.seed(3)
for g in range(5):
    M, n = len(G[g]), 5 if g < 2 else 6
    spins = [(1,) + s for s in product((1, -1), repeat=n - 1)]
    trials = 6 if g < 2 else 2
    ok = low = 0
    for trial in range(trials):
        u = [random.choice([F(1, 9), F(1, 3), F(1, 2), F(4, 5), F(19, 20), F(98, 99)]) for _ in range(M)]

        def zn(sign):
            Z = N = F(0)
            for s in spins:
                w = F(1)
                for (i, j), e, v in zip(G[g], sign, u):
                    w *= 1 + e * v * s[i] * s[j]
                Z += w
                N += w * s[1]
            return Z / len(spins), N / len(spins)
        full = [zn(e) for e in product((1, -1), repeat=M)]
        d = sum((z - 1) * (n / z) ** 2 for z, n in full) / 2**M
        cls = [zn((1,) * (M - 3) + e) for e in product((1, -1), repeat=3)]
        P = F(0)
        for i, (z, n) in enumerate(cls):
            t = n * n * (z - 1)
            for j, (y, _) in enumerate(cls):
                if j != i:
                    t *= y * y
            P += t
        Q = F(1)
        for z, _ in cls:
            Q *= z * z
        ok += d == P / (8 * Q)
        low += d < 0
    print("graph", g, ": formula right in", ok, "of", trials, ", negative in", low)
