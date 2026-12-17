"""orbits_check.py : exact values at the points where orbits.c found large negative orbits.  h = 1, all steps with sign -1 in direction s = 2.
Prints every orbit, T_0 = T(0), T(1/2), T(1), and the original difference W_h with extra steps along h of strengths p (sign +) and q (sign -)."""
from fractions import Fraction as F

P = {
    "r=3": "2:0.0062 3:0.9970 4:0.0030 5:0.9970 6:0.0030 7:0.0319 u:0.0030",
    "r=4": "2:0.9946 3:0.9970 4:0.9970 5:0.0254 6:0.0387 7:0.0077 8:0.9960 9:0.9970 10:0.0030 11:0.9970 12:0.0353 13:0.0047 14:0.9970 15:0.0168 u:0.0030",
    "r=4 mild": "2:0.9500 3:0.9500 4:0.9500 5:0.1072 6:0.1368 7:0.0500 8:0.9500 9:0.1087 10:0.1364 11:0.0500 12:0.0500 13:0.9500 14:0.9500 15:0.9500 u:0.0500",
    "r=4 sign": "2:0.0030 3:0.9969 4:0.9970 5:0.6224 6:0.0030 7:0.7749 8:0.0030 9:0.9970 10:0.0031 11:0.0030 12:0.9970 13:0.0030 14:0.9970 15:0.9970 u:0.0030",
}


def walk(n, steps):
    a, b = [F(1)] + [F(0)] * (n - 1), [F(1)] + [F(0)] * (n - 1)
    for v, e, u in steps:
        p, q = (1 + u) / 2, (1 - u) / 2
        a, b = [p * a[w] + q * a[w ^ v] for w in range(n)], [p * b[w] + e * q * b[w ^ v] for w in range(n)]
    return a, b


def W(n, st):
    a, b = walk(n, st)
    N2 = sum(x * x for x in b)
    return sum(b[w] ** 2 * (1 - (a[w ^ 1] / a[w]) ** 2) for w in range(n)) / N2


for name, s in P.items():
    st = [(int(x.split(":")[0]), 1, F(x.split(":")[1])) for x in s.split() if x[0] != "u"]
    st.append((2, -1, F(s.split("u:")[1])))
    n = 8 if name == "r=3" else 16
    a, b = walk(n, st)
    orb = {}
    tot = [F(0)] * 3
    for w in range(0, n, 2):
        A, B, g, f = a[w], a[w ^ 1], b[w] / a[w], b[w ^ 1] / a[w ^ 1]
        t, y = (A - B) / (A + B), A * B * (g * g - f * f)
        orb[w & ~3] = orb.get(w & ~3, 0) + t * y
        for i, z in enumerate((F(0), F(1, 2), F(1))): tot[i] += 4 * t * y / (1 - z * t * t)
    print(name, "orbits / orbit of 0:", ["%.5f" % (v / orb[0]) for v in orb.values()])
    print("   T(0), T(1/2), T(1):", ["%.4e" % x for x in tot], " W_h / sum M^2:", ["p=%s q=%s %.3e" % (p, q, W(n, st + [(1, 1, p), (1, -1, q)])) for p, q in ((F(1), F(1)), (F(1), F(1, 2)), (F(1, 2), F(1)), (F(1), F(1, 10)))])
