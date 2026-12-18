"""Exact checks.
1. The solvable row: (1), (2), (3) of the proof page, by going through all rows.
2. Any law of lengths: for a function f of rows with m-1 jobs let Wf(k) be the sum over places of (k_x - 1)^+ f(k - x),
   one waiting job left out. Then
   L_m(Wf)(k) = W(L_(m-1) f)(k) + sum_(x sends a job onto a busy place) f(k-x) - sum_(k_x>=2) f((k-x) after a move of x).
   Random f, whole numbers.
3. The solvable row: with a waiting job left out it is exactly the row with m-1 jobs at rest; with any job left out it is not.
"""
import random
from fractions import Fraction as F
from ring_rows import rows, moves, less


def main():
    random.seed(5)
    cases = eq = 0
    for th in (F(1, 7), F(1, 2), F(4, 5)):
        geo = lambda l: th ** (l - 1)
        for n in range(1, 5):
            Z, b, T, law = {0: F(1)}, {}, {}, {}
            for m in range(1, 6):
                w = {k: (1 - th) ** sum(c > 0 for c in k) for k in rows(n, m)}
                law[m] = w
                flow = {k: F(0) for k in w}
                hops = F(0)
                for k in w:
                    for x in range(n):
                        if k[x]:
                            for s, c, _, l in moves(k, x, geo):
                                flow[s] += w[k] * c
                                flow[k] -= w[k] * c
                                hops += w[k] * c * l
                assert not any(flow.values())
                Z[m] = sum(w.values())
                b[m] = sum(w[k] * sum(c > 0 for c in k) for k in w) / Z[m]
                T[m] = n * m * Z[m] / hops
                if m > 1:
                    assert T[m] == m * Z[m] / Z[m - 1]
                    assert T[m] == m - 1 + (1 - th) * n + th * b[m - 1]
                    wait, anyj = {}, {}
                    for k in w:
                        for x in range(n):
                            if k[x]:
                                j = less(k, x)
                                wait[j] = wait.get(j, 0) + (k[x] - 1) * w[k]
                                anyj[j] = anyj.get(j, 0) + k[x] * w[k]
                    assert all(wait[j] == (m - 1) * law[m - 1][j] for j in wait)
                    assert all(anyj[j] == (m - 1 + (1 - th) * n + th * sum(c > 0 for c in j)) * law[m - 1][j] for j in anyj)
                assert b[m] == m - m * (m - 1) / T[m]
                cases += 1
    for a2, a3 in ((1, 0), (2, 0), (3, 2)):                       # chances over 7
        tail = lambda l: [0, 7, a2 + a3, a3, 0, 0, 0, 0][l]
        for n in range(2, 6):
            for m in range(2, 6):
                f = {k: random.randint(-50, 50) for k in rows(n, m - 1)}
                Wf = {k: sum((k[x] - 1) * f[less(k, x)] for x in range(n) if k[x] > 1) for k in rows(n, m)}
                Lf = {k: sum(c * (f[s] - f[k]) for x in range(n) if k[x] for s, c, _, _ in moves(k, x, tail)) for k in f}
                for k in Wf:
                    left = sum(c * (Wf[s] - Wf[k]) for x in range(n) if k[x] for s, c, _, _ in moves(k, x, tail))
                    right = sum((k[x] - 1) * Lf[less(k, x)] for x in range(n) if k[x] > 1)
                    for x in range(n):
                        if k[x]:
                            j = less(k, x)
                            right += sum(c * f[j] for _, c, busy, _ in moves(k, x, tail) if busy)
                            if k[x] > 1:
                                right -= sum(c * f[s] for s, c, _, _ in moves(j, x, tail))
                    assert left == right, (n, m, k)
                    eq += 1
    print("(1)-(3), rest, waiting job:", cases, "cases exact;  equation:", eq, "rows exact")


if __name__ == "__main__":
    main()
