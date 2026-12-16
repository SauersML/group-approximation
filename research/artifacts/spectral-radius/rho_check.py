"""Checks for the page "every number in (0,1] is a spectral radius".

Groups: B = free group on x, y. G_0 = <a, B | a^2, [a, g a g^-1] = c_g central>
(c_g = c_(g^-1), of order 2).  G_I = G_0 / <c_g : g in I>.
Walk on G_I: uniform on a, x, x^-1, y, y^-1.  z = parameter of the series.

1. Exact, small lengths: list all words of length k that are trivial in G_I
   and compare with the crossing rule (positions x, xg, x, xg in this order).
2. The inequality "one relation at level n <= all relations at level n+1".
3. The place of the minimum in the free product with a free group of rank m.
"""
from fractions import Fraction as Q
from itertools import product
import math

LET = "axXyY"
INV = {"x": "X", "X": "x", "y": "Y", "Y": "y"}


def mul(w, l):
    return w[:-1] if w and w[-1] == INV[l] else w + l


def inv(w):
    return "".join(INV[c] for c in reversed(w))


def red(u, v):
    for c in v:
        u = mul(u, c)
    return u


def value(word):
    """None if not in the centre, else the set of g (up to inverse) with c_g"""
    pos, seq = "", []
    for l in word:
        if l == "a":
            seq.append(pos)
        else:
            pos = mul(pos, l)
    if pos:
        return None
    if any(seq.count(p) % 2 for p in set(seq)):
        return None
    out = set()
    # sort by exchanging neighbours; every exchange of p, q gives c_(p^-1 q)
    s = list(seq)
    for i in range(len(s)):
        for j in range(len(s) - 1 - i):
            if s[j] > s[j + 1]:
                g = red(inv(s[j]), s[j + 1])
                out ^= {min(g, inv(g))}
                s[j], s[j + 1] = s[j + 1], s[j]
    return frozenset(out)


def crossing(word, g):
    """does the path toggle at p, q, p, q in this order with p^-1 q = g^+-1 ?"""
    pos, seq = "", []
    for l in word:
        if l == "a":
            seq.append(pos)
        else:
            pos = mul(pos, l)
    for p in set(seq):
        for h in (g, inv(g)):
            q, want, k = red(p, h), 0, 0
            for s in seq:
                if s == (p if k % 2 == 0 else q):
                    k += 1
            if k >= 4:
                return True
    return False


# --- 1 -------------------------------------------------------------------
KMAX = 8
bad = cnt = central = 0
for k in range(1, KMAX + 1):
    for w in product(LET, repeat=k):
        # quick test: the free letters must cancel
        if sum(1 if c == "x" else -1 if c == "X" else 0 for c in w):
            continue
        if sum(1 if c == "y" else -1 if c == "Y" else 0 for c in w):
            continue
        v = value(w)
        if v is None:
            continue
        cnt += 1
        if v:
            central += 1
            for g in v:
                if not crossing(w, g):
                    bad += 1
print("words that are central:", cnt, " not trivial:", central,
      " without crossing (must be 0):", bad)
w = "a" + "xy" + "a" + "YX" + "a" + "xy" + "a" + "YX"
print("commutator word gives", set(value(w)), "(must be one element)")


# --- 2 -------------------------------------------------------------------
def f_of(z):
    """first hitting series of a neighbour: f = (z/5)(1 + f + 3 f^2)"""
    q = z / 5
    return ((1 - q) - math.sqrt((1 - q) ** 2 - 12 * q * q)) / (6 * q)


def green(z):
    q = z / 5
    return 1 / (1 - q - 4 * q * f_of(z))


def conv(z, n):
    """sum over p in B of G(e,p) G(ph,e), |h| = n, exact on the tree"""
    f, g = f_of(z), green(z)
    # p leaves the segment [e, h^-1] at one of its n+1 points, then goes away
    r = f * f
    tail_end = 1 + 3 * r / (1 - 3 * r)      # 3 free directions at an end
    tail_mid = 1 + 2 * r / (1 - 3 * r)      # 2 free directions inside
    if n == 0:
        return g * g * (1 + 4 * r / (1 - 3 * r))
    return g * g * f ** n * (2 * tail_end + (n - 1) * tail_mid)


def upper(z, n):
    return 2 * f_of(z) ** (3 * n) * conv(z, n)


def lower(z, n):
    return 2 * 3 ** n * (z / 5) ** (4 * n + 8)


for z in (0.05, 0.1, 0.3, 0.5, 0.7):
    ratio = (5 * f_of(z) / z) ** 4 / 3
    n0 = next((n for n in range(1, 3000)
               if all(math.log(2) + 3 * j * math.log(f_of(z)) + math.log(conv(z, 1)) * 0
                      + math.log(green(z) ** 2) + j * math.log(f_of(z))
                      + math.log(2 * (1 + 3 * f_of(z) ** 2 / (1 - 3 * f_of(z) ** 2))
                                 + (j - 1) * (1 + 2 * f_of(z) ** 2 / (1 - 3 * f_of(z) ** 2)))
                      <= math.log(2) + j * math.log(3) + (4 * j + 8) * math.log(z / 5)
                      for j in range(n, n + 400))), None)
    print(f"z={z}: (5f/z)^4/3 = {ratio:.4f} (must be < 1), inequality from n = {n0}")

# check conv against a direct sum of the series: sum (k+1) z^k p_k(h)
z, n = 0.6, 2
K = 60
prob = {0: 1.0}
# distance to h along the tree is not Markov from e; use p_k(h) = p_k(|h|) / sphere
dist = [1.0] + [0.0] * (K + 2)
s = 0.0
for k in range(K):
    s += (k + 1) * z ** k * dist[n] / (4 * 3 ** (n - 1))
    new = [0.0] * (K + 3)
    for d, p in enumerate(dist):
        if p:
            new[d] += p / 5
            if d == 0:
                new[1] += 4 * p / 5
            else:
                new[d - 1] += p / 5
                if d + 1 < K + 3:
                    new[d + 1] += 3 * p / 5
    dist = new
print("convolution on the tree:", round(conv(z, n), 10), "series:", round(s, 10))

# --- 3 -------------------------------------------------------------------
for m in (28, 30):
    tau = 0.5 * math.sqrt(1 / (1 - 1 / m) ** 2 - 1)
    print(f"m={m}: the minimum has 5 tau <= {5 * tau:.4f} (must be <= 0.7)")
assert bad == 0
print("done")
