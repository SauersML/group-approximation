"""Exact check of the formula R/2 = sum_k A_k Q_k, for any law of lengths (A_k = chance of a wish >= k, A_1 = 1).
Q_k = ((N-1)/n) E sum over jobs i with at least k empty steps in front of pi_i after k-1 steps,
pi_i = chance that spot i-1 stays free if m-1 cars are thrown on the places other than one of arc i.
Also Q_1 = 1 >= Q_2 >= ... >= 0, and Q_2 <= E#(x_i >= 2) (n-1)/(N-2)."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb


def comps(n, m):
    if m == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for r in comps(n - a, m - 1):
            yield (a,) + r


@lru_cache(None)
def free(arcs):
    """arcs: number of places of each arc; m-1 cars on different places. law of the free spot."""
    m = len(arcs)
    place = [i for i, a in enumerate(arcs) for _ in range(a)]
    out = [0] * m
    for c in combinations(place, m - 1):
        taken = [False] * m
        for w in c:
            while taken[w]:
                w = (w + 1) % m
            taken[w] = True
        out[taken.index(False)] += 1
    t = comb(len(place), m - 1)
    return [F(o, t) for o in out]


def solve(n, m, a):
    st = list(comps(n, m))
    ix = {s: i for i, s in enumerate(st)}
    S = len(st)
    M = [[F(0)] * (S + 1) for _ in range(S)]
    for s in st:
        for j in range(m):
            if s[j]:
                for l, al in enumerate(a, 1):
                    k = min(l, s[j])
                    y = list(s)
                    y[j] -= k
                    y[j - 1] += k
                    M[ix[tuple(y)]][ix[s]] += al
                    M[ix[s]][ix[s]] -= al
    M[S - 1] = [F(1)] * (S + 1)
    for c in range(S):
        p = next(i for i in range(c, S) if M[i][c])
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        M[c] = [v / d for v in M[c]]
        for i in range(S):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return st, [r[S] for r in M]


cnt = 0
for a in ([F(1, 2), F(1, 2)], [F(1, 5), F(3, 10), F(1, 2)], [F(1, 7), F(0), F(6, 7)], [F(1, 4)] * 4):
    A = [sum(a[k:]) for k in range(len(a))]
    for n in range(1, 5):
        for m in range(2, 5):
            N = n + m
            st, p = solve(n, m, a)
            H = sum(w * sum(A[k] for x in s for k in range(len(A)) if x > k) for s, w in zip(st, p))
            Q = []
            for k in range(1, len(A) + 1):
                q = F(0)
                for s, w in zip(st, p):
                    for i in range(m):
                        if s[i] >= k:
                            arcs = [x + 1 for x in s]
                            arcs[i] -= k            # k-1 hops done, one more place left out
                            arcs[i - 1] += k - 1
                            q += w * free(tuple(arcs))[i - 1]
                Q.append(q * F(N - 1, n))
            assert Q[0] == 1 and all(x >= y >= 0 for x, y in zip(Q, Q[1:]))
            two = sum(w * sum(x >= 2 for x in s) for s, w in zip(st, p))
            assert N < 3 or Q[1] <= two * F(n - 1, N - 2)
            assert F(N - 1, n * m) * H == sum(x * y for x, y in zip(A, Q)), (n, m, a)
            cnt += 1
print("R/2 = sum A_k Q_k and the bounds:", cnt, "cases, exact")
