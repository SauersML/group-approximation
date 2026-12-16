"""Largest shelter inside a ball. F is a shelter for S if every g in F has one w with g w in F and g s w in F for all s in S.

With f = g w this says: (g s g^-1) f in F for all s. Start with a ball and throw out bad g until nothing changes: what is left
is the largest shelter inside the ball (unions of shelters are shelters).
"""
import sys
import time


def ball(one, gens, mul, r):
    seen, last = {one}, [one]
    for _ in range(r):
        new = []
        for g in last:
            for s in gens:
                h = mul(g, s)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        last = new
    return seen


def largest(F, S, mul, inv):
    F = set(F)
    conj = {g: [mul(mul(g, s), inv(g)) for s in S] for g in F}
    good = {}
    rounds = 0
    while F:
        rounds += 1
        order, bad = list(F), []
        for g in order:
            f = good.get(g)
            if f in F and all(mul(c, f) in F for c in conj[g]):
                continue
            for f in order:
                for c in conj[g]:
                    if mul(c, f) not in F:
                        break
                else:
                    good[g] = f
                    break
            else:
                bad.append(g)
        if not bad:
            break
        F.difference_update(bad)
    return F, rounds


def late(one, S, mul, lag):
    """All products of at most lag mistakes."""
    return [s for s in ball(one, S, mul, lag) if s != one]


# ---- groups x -> M^k x + v in the plane, as (v1, v2, k), M of finite or infinite order
def plane(M, order=0):
    def power(k):
        A = (1, 0, 0, 1)
        a, b, c, d = M
        det = a * d - b * c
        B = M if k >= 0 else (d * det, -b * det, -c * det, a * det)
        for _ in range(abs(k)):
            A = (A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3])
        return A
    P = {}

    def pw(k):
        if k not in P:
            P[k] = power(k)
        return P[k]

    def red(k):
        return k % order if order else k

    def mul(g, h):
        a, b, c, d = pw(g[2])
        return g[0] + a * h[0] + b * h[1], g[1] + c * h[0] + d * h[1], red(g[2] + h[2])

    def inv(g):
        a, b, c, d = pw(red(-g[2]))
        return -a * g[0] - b * g[1], -c * g[0] - d * g[1], red(-g[2])
    S = [(1, 0, 0), (-1, 0, 0), (0, 0, red(1)), (0, 0, red(-1))]
    return (0, 0, 0), sorted(set(S)), mul, inv


def grigorchuk(n=8):
    """Permutations of the 2^n words of length n, as bytes; g h means first g, then h."""
    N = 1 << n

    def act(x, t):
        w = [(t >> (n - 1 - i)) & 1 for i in range(n)]
        i = 0
        while i < n:
            if x == "a":
                w[i] ^= 1
                break
            if w[i] == 0:
                x = {"b": "a", "c": "a", "d": "1"}[x]
                if x == "1":
                    break
            else:
                x = {"b": "c", "c": "d", "d": "b"}[x]
            i += 1
        return sum(b << (n - 1 - i) for i, b in enumerate(w))
    S = [bytes(act(x, t) for t in range(N)) for x in "abcd"]

    def inv(g):
        r = bytearray(N)
        for i, x in enumerate(g):
            r[x] = i
        return bytes(r)
    return bytes(range(N)), S, (lambda g, h: g.translate(h)), inv


def heis():
    return ((0, 0, 0), [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)],
            lambda g, h: (g[0] + h[0], g[1] + h[1], g[2] + h[2] + g[0] * h[1]), lambda g: (-g[0], -g[1], -g[2] + g[0] * g[1]))


def run(name, G, r, lag=1):
    t = time.time()
    one, S, mul, inv = G
    B = ball(one, S, mul, r)
    F, k = largest(B, late(one, S, mul, lag), mul, inv)
    print(f"{name}, {lag} late, ball of radius {r} with {len(B)} elements: largest shelter {len(F)} ({k} rounds, {time.time() - t:.1f} s)", flush=True)
    return F


HEX, SQ = (0, -1, 1, 1), (0, -1, 1, 0)
if __name__ == "__main__":
    w = sys.argv[1]
    if w == "grig":
        for r in range(2, int(sys.argv[2]) + 1):
            run("Grigorchuk", grigorchuk(), r)
    else:
        for r in (3, 5, 7):
            run("infinite dihedral x Z (M = -1)", plane((-1, 0, 0, -1), 2), r)
        for r in (2, 3, 4, 5, 6, 7):
            run("p6", plane(HEX, 6), r)
        for r in (4, 6, 8):
            run("p6", plane(HEX, 6), r, 2)
        for r in (4, 6, 8):
            run("p4", plane(SQ, 4), r)
        for r in (2, 3, 4, 5):
            run("Heisenberg", heis(), r)
        for r in (2, 3, 4, 5, 6):
            run("trace 3", plane((2, 1, 1, 1)), r)
        for r in (3, 4, 5, 6):
            run("trace -3", plane((-2, -1, -1, -1)), r)
