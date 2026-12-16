"""Sizes (r, d) that remain in part 5 of op-hadwiger-matroid-bodies-proof.

For corank r and d elements, n = d - r, the proof gives a full scheme if for
each basis B
        L(c) >= 1 + ln D(r, n),        D = Delannoy number,
where c = (c_1 <= ... <= c_r), c_j = |C(j,B)| - 1, and L(c) is a lower bound
for 2^r p_B.  The numbers c_j satisfy (Lemma 6)
    c_j >= 2,
    c_1 + ... + c_r >= 2n,
    d <= kappa(k) + sum of the r-k smallest (c_j + 1),   k = 0..r.
This program computes the minimum of L(c) over all such c.  It uses
    H(c) = (21/20)^t * prod 2c_j/(c_j+1),   t = pairs(m, n), m = #{c_j = 2},
    G(c) = 2^r (1 + sum(1/c_j)/n)^(-n)      (only for n <= r).
Usage: matroid_list.py r [r ...]
"""
import sys
from itertools import combinations_with_replacement as cwr
from math import comb, exp, inf, log


def kappa(a):
    return (0, 1, 3, 5, 7)[a] if a <= 4 else a * a + a - 1


def delannoy(r, n):
    return sum(comb(r, k) * comb(n, k) * 2 ** k for k in range(min(r, n) + 1))


def pairs(m, n):
    """m edges on n vertices contain this many disjoint pairs of
    neighbouring edges: at most n//2 components, one edge left in each."""
    odd = min(m, n // 2)
    if (m - odd) % 2:
        odd -= 1
    return (m - odd) // 2


def w(c):
    return log(2 * c / (c + 1))


def feasible(c, r, d):
    n = d - r
    if sum(c) < 2 * n:
        return False
    p = 0
    for i in range(r + 1):
        if p < d - kappa(r - i):
            return False
        if i < r:
            p += c[i] + 1
    return True


def min_small(r, n):
    """n <= r: all vectors c with entries 2..n."""
    best = (inf, None)
    for c in cwr(range(2, n + 1), r):
        if not feasible(c, r, r + n):
            continue
        h = sum(map(w, c)) + pairs(c.count(2), n) * log(21 / 20)
        g = r * log(2) - n * log(1 + sum(1 / x for x in c) / n)
        best = min(best, (max(h, g), c))
    return best


def min_large(r, n):
    """n > r: dynamic programming over c in increasing order, only H."""
    d = r + n
    cap = 2 * n + r
    need = [d - kappa(r - i) for i in range(r + 1)]
    need[r] = max(need[r], cap)
    f = [[(inf, None)] * (cap + 1) for _ in range(r + 1)]
    for m in range(r + 1):
        if 3 * m < need[m]:
            break
        f[m][min(cap, 3 * m)] = (m * w(2) + pairs(m, n) * log(21 / 20),
                                 (2,) * m)
    for c in range(3, n + 1):
        wc = w(c)
        for i in range(r):
            row, nxt = f[i], f[i + 1]
            for p in range(cap + 1):
                v = row[p]
                if v[1] is None:
                    continue
                q = min(cap, p + c + 1)
                if q >= need[i + 1] and v[0] + wc < nxt[q][0]:
                    nxt[q] = (v[0] + wc, v[1] + (c,))
    return f[r][cap]


def main():
    for r in map(int, sys.argv[1:]):
        left, tight = [], (inf, None)
        for n in range(4, r * r):
            d = r + n
            best, c = min_small(r, n) if n <= r else min_large(r, n)
            if c is None:
                print("r", r, "d", d, "no vector c")
                continue
            need = 1 + log(delannoy(r, n))
            gap = exp(best) - need
            tight = min(tight, (abs(gap), d))
            if gap < 0:
                left.append(d)
                if r >= 8:
                    print("r", r, "d", d, "L %.3f need %.3f" %
                          (exp(best), need), "c", c)
        print("r", r, "remaining d:", left, "smallest |gap| %.4f at d=%s"
              % tight, flush=True)


if __name__ == "__main__":
    main()
