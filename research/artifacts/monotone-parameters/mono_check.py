"""Small checks for the two examples in F_2 x F_2.

1. Speed.  S = {a,A,b,B} x {1,t,T,u,U} (20 steps).  In the ball of radius 3 the
   word length of (q,n) is compared with the formula
       |(q,n)| = |q|                      if |n| <= |q|,
       |(q,n)| = |n| or |n|+1 (parity of |q|)  if |n| > |q|.
2. Cheeger constant.  S = {(a,1),(a,t),(b,1),(b,u)} and inverses (8 steps).
   For the rectangles {a^i t^j : 0<=i<L, 0<=j<L} the boundary share is computed
   exactly; it must be > 1/2 and tend to 1/2.
Free group elements are reduced strings; the inverse is the other case.
"""
from fractions import Fraction as Fr


def mul(x, y):
    x = list(x)
    for c in y:
        if x and x[-1] == c.swapcase():
            x.pop()
        else:
            x.append(c)
    return "".join(x)


def step(p, s):
    return (mul(p[0], s[0]), mul(p[1], s[1]))


# 1. speed example
S = [(x, y) for x in "aAbB" for y in ["", "t", "T", "u", "U"]]
dist = {("", ""): 0}
layer = [("", "")]
for r in range(1, 4):
    new = []
    for p in layer:
        for s in S:
            q = step(p, s)
            if q not in dist:
                dist[q] = r
                new.append(q)
    layer = new


def formula(p):
    q, n = len(p[0]), len(p[1])
    if n <= q:
        return q
    return n if (n - q) % 2 == 0 else n + 1


bad = [p for p in dist if formula(p) != dist[p]]
print("elements of length <= 3:", len(dist), " wrong:", len(bad))
print("speeds: quotient", Fr(3, 4) - Fr(1, 4), " kernel part", Fr(4, 5) * Fr(1, 2))

# 2. Cheeger example
half = [("a", ""), ("a", "t"), ("b", ""), ("b", "u")]
T = half + [(x.swapcase(), y.swapcase()) for x, y in half]
for L in (1, 2, 4, 8, 16, 32):
    X = {("a" * i, "t" * j) for i in range(L) for j in range(L)}
    out = sum(1 for p in X for s in T if step(p, s) not in X)
    share = Fr(out, len(T) * len(X))
    print(L, share, float(share), share > Fr(1, 2))
