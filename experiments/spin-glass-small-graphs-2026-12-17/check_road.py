"""check_road.py : numbers for the section "Where this leads" and the reader's three statements on the flip inequality. All signs, all spins; fractions
unless the exponent n is not whole. Points 0, 1 are marked."""
import itertools
import math
import random
from fractions import Fraction as F


def table(n, ed, us):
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


print("1. E g^2 for a bond 4/5 and beside it a second way of strength p (two bonds p, 1):")
for p in (F(0), F(1, 4), F(1, 2), F(3, 4), F(9, 10), F(99, 100)):
    T = table(2, [(0, 1), (0, 1)], [F(4, 5), p])
    print("   p =", p, " %.6f" % mean((N / Z) ** 2 for Z, N in T.values()))

print("2. exponent: triangle a = g = 99/100, d = 1/2, weak bond w = 1/1000 beside 0-2, flipped; (E g^2 Z^n - E g^2 Z_h^n) / w^2")
T = table(3, [(0, 2), (0, 1), (2, 1), (0, 2)], [F(99, 100), F(99, 100), F(1, 2), F(1, 1000)])
h = (1, 1, 1, -1)
for n in (F(1, 2), 1, F(3, 2), F(19, 10), 2, 3, 4):
    if isinstance(n, int): v = float(mean((N / Z) ** 2 * (Z ** n - T[flip(J, h)][0] ** n) for J, (Z, N) in T.items()) * 10 ** 6)
    else: v = math.fsum(float((N / Z) ** 2) * (float(Z) ** float(n) - float(T[flip(J, h)][0]) ** float(n)) for J, (Z, N) in T.items()) / len(T) * 1e6
    print("   n =", n, " %.5f" % v)

random.seed(2)
one = form = 0
for run in range(20):
    ed = [(0, 1), (0, 2), (2, 1), (2, 3), (3, 1)]
    us = [F(random.randint(1, 19), 20) for _ in ed]
    T = table(4, ed, us)
    # 3. one flipped bond e = (2,3) of strength u, the rest without it
    e, u = 3, us[3]
    rest = [i for i in range(5) if i != e]
    s0 = {}
    for J in itertools.product((1, -1), repeat=4):
        m = [F(0)] * 4
        for s in itertools.product((1, -1), repeat=3):
            s, w = (1,) + s, F(1)
            for i, j in zip(rest, J): w *= 1 + j * s[ed[i][0]] * s[ed[i][1]] * us[i]
            for k, o in enumerate((1, s[2] * s[3], s[1], s[1] * s[2] * s[3])): m[k] += w * o / 8
        s0[J] = m[0], m[1] / m[0], m[2] / m[0], m[3] / m[0]
    hh = tuple(-1 if i == e else 1 for i in range(5))
    left = mean((N / Z) ** 2 * (Z ** 2 - T[flip(J, hh)][0] ** 2) for J, (Z, N) in T.items())
    one += left == 8 * u ** 2 * mean(z ** 2 * b * (d - b * c) * (c - u ** 2 * b * d) / (1 - u ** 2 * b ** 2) ** 2 for z, b, c, d in s0.values())
    # 4. E g^2 Z_h^2 as a sum over q in the ferromagnet W, tilted signs
    hh = tuple(random.choice((1, -1)) for _ in ed)
    left = mean((N / Z * T[flip(J, hh)][0]) ** 2 for J, (Z, N) in T.items())
    right = F(0)
    for q in itertools.product((1, -1), repeat=3):
        q, W, G = (1,) + q, F(1), F(0)
        Q = [q[a] * q[b] for a, b in ed]
        for x, w in zip(Q, us): W *= 1 + w * w * x
        for J, (Z, N) in T.items():
            pr = F(1)
            for j, x, w in zip(J, Q, us): pr *= (1 + (j * 2 * w / (1 + w * w) if x == 1 else F(0))) / 2
            G += pr * (T[flip(J, hh)][0] / Z) ** 2
        right += q[1] * W * G / 8
    form += left == right
print("3. formula for one flipped bond:", one, "of 20;  4. form in the ferromagnet W:", form, "of 20")

print("5. one bond, normal coupling: 1 - E tanh(b J)^2 against sqrt(2/pi)/b")
for b in (0.5, 1, 2, 5, 20):
    N = 200000
    v = sum((1 - math.tanh(b * x) ** 2) * math.exp(-x * x / 2) for x in (-8 + 16 * (i + 0.5) / N for i in range(N))) * 16 / N / math.sqrt(2 * math.pi)
    print("   b =", b, " %.5f <= %.5f" % (v, math.sqrt(2 / math.pi) / b))
