"""walk2_check.py : exact values of T(y) and S(1,y) at points where walk2.c reported a negative sum for r = 4, and at random points. Fractions."""
import random
from fractions import Fraction as F


def TS(r, steps, y):
    n = 1 << r
    a, b = [F(1)] + [F(0)] * (n - 1), [F(1)] + [F(0)] * (n - 1)
    for v, e, u in steps:
        p, q = (1 + u) / 2, (1 - u) / 2
        a, b = [p * a[w] + q * a[w ^ v] for w in range(n)], [p * b[w] + e * q * b[w ^ v] for w in range(n)]
    T = S = ab = F(0)
    for w in range(0, n, 2):
        A, B, G, H = a[w], a[w ^ 1], b[w], b[w ^ 1]
        P, Q, K, L, R = A + B, A - B, 4 * A * B, 2 * (G * B + H * A), 2 * (G * B - H * A)
        if K == 0: return None
        D = P * P - y * Q * Q
        c = P * Q * L * R / (K * D)
        T += c
        ab += abs(c)
        S += (1 - y) * (P * Q * L) ** 2 / (K * D * D)
    return T, T + S, ab


def read(s): return [(int(x[:-6]), 1 if x[-6] == "+" else -1, F(x[-5:])) for x in s.split()]


if __name__ == "__main__":
    pts = {0: "2+0.020 2-0.020 3+0.020 4-0.020 5+0.020 5-0.020 6+0.020 6-0.020 7-0.020 8+0.020 8-0.022 9+0.020 9-0.020 10-0.026 11+0.020 12+0.020 12-0.020 13+0.025 13-0.020 14+0.020 15-0.020",
           1: "2+0.020 2-0.020 3+0.020 4+0.020 4-0.020 5+0.020 6+0.020 6-0.020 7-0.020 8-0.020 9+0.020 9-0.020 10+0.020 10-0.020 11+0.020 11-0.020 12+0.020 12-0.020 13-0.045 14+0.020 14-0.020 15+0.020 15-0.020",
           2: "2+0.102 4+0.020 4-0.020 5+0.043 5-0.020 6-0.020 7+0.020 7-0.024 8+0.020 8-0.020 9+0.020 9-0.020 10+0.020 10-0.020 11+0.020 12+0.020 12-0.020 13-0.025 14+0.020 14-0.020 15+0.020 15-0.023"}
    for k, s in pts.items():
        for y in (F(0), F(1, 2), F(9, 10)):
            T, S, ab = TS(4, read(s), y)
            print("point", k, "y", y, "T %.3e" % T, "S %.3e" % S, "T/sum of sizes %.4f" % (T / ab))
    random.seed(6)
    for r, runs in ((3, 1500), (4, 300)):
        bad, low = [0, 0], None
        for _ in range(runs):
            st = [(v, e, F(random.choice((1, 4, 10, 16, 19)), 20)) for v in range(2, 1 << r) for e in (1, -1) if random.random() < 0.5]
            y = F(random.choice((0, 0, 1, 2, 3, 4)), 4)
            z = TS(r, st, y)
            if z is None or z[2] == 0: continue
            bad[0] += z[0] < 0
            bad[1] += z[1] < 0
            if low is None or z[0] / z[2] < low: low = z[0] / z[2]
        print("r", r, "random points", runs, "T < 0:", bad[0], "S < 0:", bad[1], "smallest T / sum of sizes %.3e" % low)
