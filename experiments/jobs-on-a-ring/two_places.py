"""n = 2, q = 0, exact. A job at a busy place goes on at rate P; at rate c as well if the next place is busy; at rate D by two if it is empty.
Checks: weights (P+c)/P at the ends, 1 inside, are at rest; the formula for R(2,m); D >= c <=> (J) for all m (D < c: finds an m where it fails);
for D = c the weights are those of the solvable row with th = c/(P+c), up to a factor."""
from fractions import Fraction as F
from itertools import product


def row(m, P, c, D):
    """moves from k jobs at place 0, m-k at place 1: list of (new k, rate, steps)"""
    def out(k):
        r = []
        for busy, other, s in ((k, m - k, -1), (m - k, k, 1)):
            if busy:
                r.append((k + s, P, 1))
                r.append((k + s, c, 1) if other else (k, D, 2))
        return r
    return out


def R(m, P, c, D):
    w = [(P + c) / P if k in (0, m) else F(1) for k in range(m + 1)]
    net, hops, out = [F(0)] * (m + 1), F(0), row(m, P, c, D)
    for k in range(m + 1):
        for j, rate, s in out(k):
            net[j] += w[k] * rate
            net[k] -= w[k] * rate
            hops += w[k] * rate * s
    assert not any(net)
    return 2 * F(m + 1, m) * hops / sum(w) / 2


n = fails = 0
for P, c, D in product(map(F, (F(1, 3), 1, 5)), map(F, (0, F(1, 4), 1, 3)), map(F, (0, F(1, 4), F(9, 10), 1, 3))):
    g, d = 2 * c / P, 2 * D / P
    r = {}
    for m in range(1, 80):
        r[m] = R(m, P, c, D)
        assert r[m] == 2 * (P + c) * (1 + (d - g) / (m + 1 + g) + d / (m * (m + 1 + g)))
        if c == D:
            assert r[m] == 2 * (P + c) * (1 + 2 * c / (m * (P * (m + 1) + 2 * c)))
            assert 1 - c / (P + c) == P / (P + c)
        n += 1
    bad = [m for m in range(2, 79) if r[m + 1] + r[m - 1] < 2 * r[m]]
    assert (not bad) if D >= c else bad, (P, c, D)
    fails += bool(bad)
print(n, "values of R(2,m) exact;", fails, "of 60 rates with D < c, each fails somewhere for m < 80; none with D >= c")
