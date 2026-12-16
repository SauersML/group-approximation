"""Nine-condition test for central extensions of PSL_2(Z[1/2]) by Z/N.

E = < x, y | x^2 y x^2 = y x^2 y, x y^2 x = y^2 x y^2 >, central element c = (x^2 y)^3, E_N = E/<c^N>.
defects(x, y, X, Y, h, N) takes four permutations of range(n) as lists (X, Y stand for x', y') and
h: list with values in range(N). It returns nine proportions of points where a rule fails.
E_N is hyperlinear iff all can be made small with the first four equal to 0,
and left-right sofic iff all nine can be made small.
See research/psl2-half-triple-cover-nine-condition-test.md. Python 3, standard library only.
"""


def word(s, p, v):
    for ch in reversed(s):  # the rightmost letter acts first
        v = p[ch][v]
    return v


def defects(x, y, X, Y, h, N):
    p, n = {"x": x, "y": y, "X": X, "Y": Y}, len(x)
    assert n > 0 and all(sorted(q) == list(range(n)) for q in p.values()) and len(h) == n
    rules = [lambda v, s=s, t=t: word(s + t, p, v) == word(t + s, p, v) for s in "xy" for t in "XY"]
    rules += [lambda v, s=s: h[word(s, p, v)] == h[v] for s in ("xX", "yY")]
    rules += [lambda v, s=s, t=t: h[word(s, p, v)] == h[word(t, p, v)]
              for s, t in (("xxyxx", "yxxy"), ("xyyx", "yyxyy"))]
    rules += [lambda v: (h[word("xxyxxyxxy", p, v)] - h[v] - 1) % N == 0]
    return [sum(not r(v) for v in range(n)) / n for r in rules]


def trace_model(p):
    """The known solutions for N = 2: V = SL_2(F_p), h = sign of the trace."""
    r = range(p)
    V = [(a, b, c, d) for a in r for b in r for c in r for d in r if (a * d - b * c) % p == 1]
    idx = {v: i for i, v in enumerate(V)}

    def m(g, k):
        return ((g[0]*k[0] + g[1]*k[2]) % p, (g[0]*k[1] + g[1]*k[3]) % p,
                (g[2]*k[0] + g[3]*k[2]) % p, (g[2]*k[1] + g[3]*k[3]) % p)
    half = (p + 1) // 2
    x, y, xi, yi = (1, half, 0, 1), (1, 0, p - 1, 1), (1, p - half, 0, 1), (1, 0, 1, 1)
    h = [int(1 <= (v[0] + v[3]) % p < half) for v in V]
    return ([idx[m(x, v)] for v in V], [idx[m(y, v)] for v in V],
            [idx[m(v, xi)] for v in V], [idx[m(v, yi)] for v in V], h)


if __name__ == "__main__":
    for p in (3, 5, 7, 11):
        d = defects(*trace_model(p), 2)
        want = 1 / (p - 1) if p % 4 == 1 else 1 / (p + 1)
        assert d[:8] == [0] * 8 and abs(d[8] - want) < 1e-12
        print("N=2, p=%d, |V|=%d, failures:" % (p, p * (p * p - 1)), [round(t, 4) for t in d])
