"""planted_check.py : is E_fair <s_0 s_x>^2 <= E_planted <s_0 s_x>^2 on every graph ?  (weights Zhat^0 and Zhat^1; Zhat^2 is the ferromagnet with tanh = u^2)
Graph of attempt 5: 0-x with strength a; 0-y with strength w; y-x twice with strength p.  Exact, fractions, all signs."""
from fractions import Fraction as F
from itertools import product

BONDS = ((0, 2), (0, 1), (1, 2), (1, 2))          # 0, y = 1, x = 2


def means(u):
    tot = [F(0)] * 3
    for sg in product((1, -1), repeat=4):
        Z = N = F(0)
        for s in ((1, a, b) for a in (1, -1) for b in (1, -1)):
            q = F(1)
            for (i, j), v, e in zip(BONDS, u, sg): q *= 1 + e * v * s[i] * s[j]
            Z += q / 4
            N += q / 4 * s[0] * s[2]
        for n in range(3): tot[n] += (N / Z) ** 2 * Z ** n
    norm = 1 + (u[2] * u[3]) ** 2 + 2 * (u[0] * u[1] * u[2]) ** 2          # E Zhat^2 for this graph
    return tot[0] / 16, tot[1] / 16, tot[2] / 16 / norm


for a, w, p in ((F(9, 10), F(1, 10), F(99, 100)), (F(9, 10), F(1, 10), F(999, 1000)), (F(9, 10), F(1, 10), F(1, 2)), (F(1, 2), F(1, 10), F(99, 100)), (F(9, 10), F(9, 10), F(99, 100))):
    e0, e1, e2 = means((a, w, p, p))
    print("a %s w %s p %s: fair %.7f planted %.7f Zhat^2 %.7f | planted - fair = %s %.3e" % (a, w, p, e0, e1, e2, "NEGATIVE" if e1 < e0 else "positive", e1 - e0))
