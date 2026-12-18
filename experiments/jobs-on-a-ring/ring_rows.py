"""Jobs on a ring of n places, no moves backwards. A row is a tuple: the number of jobs at each place.
A busy place sends off one job at rate 1. The job wants to go l places; it passes empty places only,
stops at the next busy one, and goes at most n places. tail(l) is the chance of a wish >= l."""


def rows(n, m):
    if n == 1:
        yield (m,)
        return
    for a in range(m + 1):
        for r in rows(n - 1, m - a):
            yield (a,) + r


def moves(k, x, tail):
    """place x sends a job: list of (row, chance, lands on busy place, steps); tail(l) = chance of a wish >= l"""
    n = len(k)
    r = list(k)
    r[x] -= 1
    out, l = [], 1
    while True:
        y = (x + l) % n
        busy = r[y] > 0
        stop = busy or l == n
        c = tail(l) if stop else tail(l) - tail(l + 1)
        if c:
            s = r[:]
            s[y] += 1
            out.append((tuple(s), c, busy, l))
        if stop:
            return out
        l += 1


def less(k, x):
    return k[:x] + (k[x] - 1,) + k[x + 1:]


def canon(k):
    return max(k[i:] + k[:i] for i in range(len(k)))


def rest(n, m, tail):
    st = sorted({canon(k) for k in rows(n, m)})
    ix = {k: i for i, k in enumerate(st)}
    S = len(st)
    A = [[0.0] * (S + 1) for _ in range(S)]
    hop = [0.0] * S
    for k in st:
        a = ix[k]
        for x in range(n):
            if k[x]:
                for s, c, _, l in moves(k, x, tail):
                    A[ix[canon(s)]][a] += c
                    A[a][a] -= c
                    hop[a] += c * l
    A[S - 1] = [1.0] * (S + 1)
    for c in range(S):
        r = max(range(c, S), key=lambda i: abs(A[i][c]))
        A[c], A[r] = A[r], A[c]
        ac = A[c]
        for i in range(c + 1, S):
            f = A[i][c] / ac[c]
            if f:
                ai = A[i]
                for j in range(c, S + 1):
                    ai[j] -= f * ac[j]
    p = [0.0] * S
    for i in range(S - 1, -1, -1):
        p[i] = (A[i][S] - sum(A[i][j] * p[j] for j in range(i + 1, S))) / A[i][i]
    return dict(zip(st, p)), n * m / sum(x * y for x, y in zip(p, hop))
