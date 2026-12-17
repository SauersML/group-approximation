"""Extrapolate c from the coefficients of x_1^n printed by quad (order 48)."""
import re
from fractions import Fraction as F
L = open("out-b.txt").read()
L = L[L.rindex("partitions 918219"):].split("\n")[1:49]
a = [None] + [F(l.split()[1]) for l in L]
print(L[-1])
N = len(a) - 1
S = [F(0)]
for n in range(1, N + 1):
    S.append(S[-1] + a[n])


def zeta_tail(p, n):  # sum_{m>n} m^-p by Euler-Maclaurin
    M = 400
    s = sum(F(1) / F(m) ** p for m in range(n + 1, M))
    M = F(M)
    return s + 1 / ((p - 1) * M ** (p - 1)) + 1 / (2 * M ** p) + F(p, 12) / M ** (p + 1)


for K in (3, 5, 7, 9, 11):
    for top in (N - 8, N - 4, N):
        # fit a_n = sum_{q<K} A_q n^-(4+q) on the last K values up to top
        ns = list(range(top - K + 1, top + 1))
        M = [[F(1) / F(n) ** (4 + q) for q in range(K)] + [a[n]] for n in ns]
        for i in range(K):
            p = next(r for r in range(i, K) if M[r][i])
            M[i], M[p] = M[p], M[i]
            M[i] = [v / M[i][i] for v in M[i]]
            for r in range(K):
                if r != i and M[r][i]:
                    M[r] = [u - M[r][i] * v for u, v in zip(M[r], M[i])]
        A = [M[i][K] for i in range(K)]
        c = S[top] + sum(A[q] * zeta_tail(4 + q, top) for q in range(K))
        print(K, top, "c %.15f" % float(c), " ".join("%.5g" % float(v) for v in A[:4]))
