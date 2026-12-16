"""Numbers used in the text of part 1 and (6); small brute force for (H'), (G), N."""
import random
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, log, sqrt

from matroid_list import delannoy, kappa, pairs

# (6): the table for r = 11 and the induction for r up to 60
x, y = sqrt(5) - 2, (sqrt(5) - 1) / 2
print("x+y+xy", x + y + x * y, log(1 / x), log(1 / y), 2 * log(1 + sqrt(2)))
for r in range(11, 61):
    for a in range(r + 1):
        left = (4 / 3) ** r * (9 / 8) ** a
        right = 1 + 1.763 * r if a == 0 else \
            1 + 2.4063 * r + 0.4813 * (kappa(a) - 3 * a)
        assert left > right, (r, a)
        n = r if a == 0 else 2 * r + kappa(a) - 3 * a
        assert 1 + log(delannoy(r, n)) <= right
        if r == 11:
            print(a, "%.4f %.4f" % (left, right))

# simple conditions of case 1
for r in range(2, 60):
    for d in range(r + 2, 3000, 7):
        if (4 / 3) ** r >= min(d + 2, r * (2 + log(d))):
            assert (4 / 3) ** r >= 2 + log(delannoy(r, d - r))


def exact_p(edges, n):
    """E prod max over edges, by the order of the n labels: the k-th smallest
    of n uniform labels; E prod x_(k)^e_k by integration."""
    tot = F(0)
    for perm in permutations(range(n)):
        e = [0] * n
        for c in edges:
            e[max(perm[v] for v in c)] += 1
        v, s = F(1), 0
        for k in range(n):
            s += e[k] + 1
            v /= s
        tot += v
    return tot


rng = random.Random(5)
worst = 9
for _ in range(120):
    n = rng.randint(2, 5)
    r = rng.randint(1, 7)
    edges = [rng.sample(range(n), rng.choice([2, 2, 2, 3, 4][:n + 1])
                        if n >= 4 else 2) for _ in range(r)]
    p = exact_p(edges, n)
    h = F(1)
    for c in edges:
        h *= F(len(c), len(c) + 1)
    m = sum(len(c) == 2 for c in edges)
    h *= F(21, 20) ** pairs(m, n)
    g = (1 + sum(F(1, len(c)) for c in edges) / n) ** (-n)
    assert p >= h and p >= g, (edges, p, h, g)
    worst = min(worst, float(p / max(h, g)))
print("(H') and (G) hold in 120 random cases, smallest quotient", worst)

# N for uniform matroids is the Delannoy number
for d in range(2, 9):
    for r in range(d):
        B = set(range(d - r))
        N = sum(2 ** len(set(c) - B) for c in combinations(range(d), d - r))
        assert N == delannoy(r, d - r) <= 2 ** r * comb(d, r)
print("N ok")
