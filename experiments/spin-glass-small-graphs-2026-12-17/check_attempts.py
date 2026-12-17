"""check_attempts.py : exact values (fractions) for the examples and the lemma on the page. All signs, all spins.
Graph of attempt 5: bond a from 0 to 1; bond w from 0 to 2; two parallel bonds c, c from 2 to 1."""
import itertools
import random
from fractions import Fraction as F


def table(n, ed, us):
    """for all signs J: Z, N"""
    out = {}
    for J in itertools.product((1, -1), repeat=len(ed)):
        z = x = F(0)
        for s in itertools.product((1, -1), repeat=n - 1):
            s, w = (1,) + s, F(1)
            for (p, q), j, u in zip(ed, J, us): w *= 1 + j * s[p] * s[q] * u
            z += w
            x += w * s[1]
        out[J] = z / 2 ** (n - 1), x / 2 ** (n - 1)
    return out


def mean(v): v = list(v); return sum(v) / len(v)
def flip(J, h): return tuple(a * b for a, b in zip(J, h))


ed = [(0, 1), (0, 2), (2, 1), (2, 1)]
a, w, c = F(9, 10), F(1, 10), F(99, 100)
T = table(3, ed, [a, w, c, c])
g2 = {J: (N / Z) ** 2 for J, (Z, N) in T.items()}
print("a = 9/10, w = 1/10, c = 99/100")
for name, S in (("loop cc", (2, 3)), ("loop a w c", (0, 1, 2))):
    chi = lambda J: 1 if sum(J[i] < 0 for i in S) % 2 == 0 else -1
    print(" coefficient of <s0 s1>^2 at", name, "%.6f" % mean(chi(J) * g2[J] for J in T), " of Z^2: %.6f" % mean(chi(J) * T[J][0] ** 2 for J in T))
for name, h in (("one c", (1, 1, 1, -1)), ("both c", (1, 1, -1, -1)), ("a", (-1, 1, 1, 1))):
    W = mean(g2[J] * (T[J][0] ** 2 - T[flip(J, h)][0] ** 2) for J in T)
    M = mean((1 - g2[J]) * T[J][0] * (T[flip(J, h)][0] - T[J][0]) for J in T)
    print(" flip", name, ": flip inequality, right minus left %.6f" % W, "; shortcut of attempt 9, E (1-g^2) Z Z_h - E (1-g^2) Z^2 = %.6f" % M)

print("means of <s0 s1>^2 with weight Z^n must not decrease from n = 2 on")
random.seed(5)
K4 = list(itertools.combinations(range(4), 2))
bad, low = 0, 0
for run in range(60):
    us = [F(random.choice((1, 4, 10, 16, 19)), 20) for _ in K4]
    T = table(4, K4, us)
    m = [mean((N / Z) ** 2 * Z ** n for Z, N in T.values()) / mean(Z ** n for Z, N in T.values()) for n in range(0, 7)]
    bad += any(m[i] > m[i + 1] for i in range(2, 6))
    low += m[0] > m[1] or m[1] > m[2]
print(" K_4, 60 random strengths: violated for n >= 2:", bad, " not increasing somewhere between 0 and 2:", low)
T = table(3, ed, [a, w, F(9999, 10000), F(9999, 10000)])
print(" graph above, c = 0.9999: n = 0, 1/2 steps as floats:", ["%.6f" % (sum(float((N / Z) ** 2) * float(Z) ** (i / 2) for Z, N in T.values()) / sum(float(Z) ** (i / 2) for Z, N in T.values())) for i in range(0, 7)])
