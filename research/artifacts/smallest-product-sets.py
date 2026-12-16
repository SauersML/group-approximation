"""Smallest product sets: two checks for the page
product-sets-grow-by-1-2-or-infinity.

Test 1 (brute force, tiny abelian groups): min |A+B| for |A| = |B| = k equals
min over the orders h of subgroups of (2*ceil(k/h) - 1) * h.
Test 2 (lemma of Section 4): for sets O of orders that are closed under
doubling this minimum is the smallest element of O that is at least k.
Test 3 (Section 5): for a number u between 1 and 2 choose primes as in the
proof and print the largest ratio of neighbours in O near 2^J.
Usage: python3 smallest-product-sets.py
"""
from itertools import combinations, product
from math import log2, sqrt


def formula(O, k):
    return min((2 * -(-k // h) - 1) * h for h in O)


def brute(mod):
    G = list(product(*[range(m) for m in mod]))
    ix = {g: i for i, g in enumerate(G)}
    n = len(G)
    add = [[ix[tuple((a + b) % m for a, b, m in zip(g, h, mod))] for h in G] for g in G]
    out = []
    for k in range(1, n + 1):
        best = n
        sets = [c for c in combinations(range(n), k) if c[0] == 0]   # 0 in A, 0 in B
        for A in sets:
            for B in sets:
                best = min(best, len({add[a][b] for a in A for b in B}))
        out.append(best)
    return out


def is_prime(n):
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def primes_for(u, count):
    g, r, a, res = log2(u), 1 - log2(u), 3, []
    while len(res) < count:
        c = min(r, g)
        lo, hi = int(2 ** (a % 40 + 2 * c / 5) * 2 ** (a - a % 40)), 2 ** (a + c / 2)
        q = lo + 1
        while q < hi and not is_prime(q): q += 1
        if q < hi and log2(q) - a > c / 3:
            res.append(q); r -= log2(q) - a
        a += 1
    return res, r


def main():
    for mod in [(6,), (7,), (8,), (2, 4), (3, 3)]:
        n = 1
        for m in mod: n *= m
        O = [d for d in range(1, n + 1) if n % d == 0]
        got, want = brute(mod), [formula(O, k) for k in range(1, n + 1)]
        print('group', mod, got)
        assert got == want
    for M in [(1,), (1, 3), (1, 5), (1, 3, 9), (1, 7), (1, 3, 5, 15), (1, 11, 13, 143)]:
        O = sorted(2 ** j * d for j in range(14) for d in M)
        top = 2 ** 12
        for k in range(1, top):
            assert formula(O, k) == min(o for o in O if o >= k)
        big = [o for o in O if 2 ** 8 <= o <= top]
        print('orders 2^j *', M, 'largest ratio of neighbours',
              max(y / x for x, y in zip(big, big[1:])))
    for u in (1.1, 1.25, sqrt(2), 1.5, 1.618, 1.9):
        ps, rest = primes_for(u, 16)
        sums = [0.0]
        for q in ps:
            t = log2(q) - (q.bit_length() - 1)
            sums += [s + t for s in sums]
        sums = sorted(sums) + [1.0]
        ratio = 2 ** max(y - x for x, y in zip(sums, sums[1:]))
        print('u = %.4f: primes %s ..., largest ratio after 16 primes %.4f' % (u, ps[:3], ratio))
        assert abs(ratio - u) < 0.05 and ratio >= u - 1e-9


if __name__ == '__main__':
    main()
