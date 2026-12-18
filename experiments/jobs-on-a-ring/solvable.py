"""The solvable case in exact fractions: each further free place is passed with chance th.
Law of lengths: a_l = (1-th) th^(l-1). T(m) is the mean time of one lap.
1. T(m+1) = n(1-th) + (1+th)m - th m(m-1)/T(m), m >= 1,
   and T(1) = n(1-th)/(1-th^n): against the row itself (weight (1-th)^(busy places)).
2. T concave, T(m)/m falls, R/2 = (N-1)/T falls and is convex.
"""
from fractions import Fraction as F
from itertools import combinations


def direct(n, m, th):
    """law at rest guessed as (1-th)^K, K = number of runs of jobs; balance is tested."""
    N = n + m
    rows = [tuple(int(i in c) for i in range(N)) for c in map(set, combinations(range(N), m))]
    w = {s: (1 - th) ** sum(s[i] == 1 and s[(i + 1) % N] == 0 for i in range(N)) for s in rows}
    flow = {s: F(0) for s in rows}
    speed = F(0)
    for s in rows:
        for i in range(N):
            if s[i]:
                k = 1
                while s[(i + k) % N] == 0:
                    end = s[(i + k + 1) % N] == 1
                    r = th ** (k - 1) * (1 if end else 1 - th)
                    t = list(s)
                    t[i], t[(i + k) % N] = 0, 1
                    flow[tuple(t)] += r * w[s]
                    flow[s] -= r * w[s]
                    speed += r * k * w[s]
                    if end:
                        break
                    k += 1
    assert all(v == 0 for v in flow.values()), "not at rest"
    return n * m * sum(w.values()) / speed


def rec(n, M, th):
    S = sum(th ** i for i in range(n))
    T = [None, F(n) / S]
    for m in range(1, M):
        T.append(n * (1 - th) + (1 + th) * m - th * m * (m - 1) / T[m])
    return T


ths = [F(1, 9), F(1, 3), F(1, 2), F(4, 5)]
cnt = 0
for th in ths:
    for n in range(1, 6):
        T = rec(n, 5, th)
        for m in range(1, 6):
            if n + m <= 9:
                assert direct(n, m, th) == T[m], (n, m, th)
                cnt += 1
print("recursion = row at rest:", cnt, "cases, exact")
cnt = 0
for th in ths + [F(1, 1000), F(99, 100)]:
    for n in range(1, 16):
        T = rec(n, 40, th)
        for m in range(2, 39):
            assert T[m - 1] + T[m + 1] <= 2 * T[m]
            assert T[m + 1] * m <= T[m] * (m + 1)
            R = [F(n + k - 1) / T[k] for k in (m - 1, m, m + 1)]
            assert R[0] >= R[1] >= R[2] and R[0] + R[2] >= 2 * R[1]
            cnt += 1
print("concave, falling, convex:", cnt, "cases, exact")
