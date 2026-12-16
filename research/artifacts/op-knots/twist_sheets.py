"""Sheets needed to see that a twist knot is knotted.  G_m = <a, b | a w^m = w^m b>, w = b a^-1 b^-1 a.
1. The explicit permutations on p+1, p or p+2 points satisfy the relation, for odd primes p < 40 and |m| <= 60.
2. Brute force: least n <= 6 with a non-abelian map G_m -> S_n, against the bounds lam(m) <= n <= up(m).
Permutations act on the left: (f g)(x) = f(g(x)).  Exact."""
import itertools, sys, time
from math import gcd
T0 = time.process_time()
def mul(f, g): return tuple(f[i] for i in g)
def inv(f):
    r = [0]*len(f)
    for i, x in enumerate(f): r[x] = i
    return tuple(r)
def pw(f, k):
    if k < 0: f, k = inv(f), -k
    r = tuple(range(len(f)))
    while k:
        if k & 1: r = mul(r, f)
        f = mul(f, f); k >>= 1
    return r
def word(a, b): return mul(mul(b, inv(a)), mul(inv(b), a))
def holds(a, b, m):
    w = pw(word(a, b), m); return mul(a, w) == mul(w, b)
primes = [p for p in range(3, 40) if all(p % q for q in range(2, p))]

def generic(p, m):            # p does not divide m(2m+1): points 0..p-1 and p = infinity
    half, c = pow(2, -1, p), m*(2*m+1)*pow(4, -1, p) % p
    a = tuple([p if x == 0 else (half + c*pow(x, -1, p)) % p for x in range(p)] + [half])
    h = tuple([(x+m) % p for x in range(p)] + [p])
    return a, mul(inv(h), mul(a, h))
def special(p, m):            # p divides 2m+1: p points if p = 1 mod 4, else p+2
    n = p if p % 4 == 1 else p+2
    pairs = [(x, p-x) for x in range(1, (p+1)//2)] + ([(p, p+1)] if n > p else [])
    g = list(range(n))
    for (x, y), (u, v) in zip(pairs[::2], pairs[1::2]): g[x], g[u], g[y], g[v] = u, y, v, x    # 4-cycle x u y v
    h = tuple([(x+m) % p for x in range(p)] + list(range(p, n)))
    a = mul(inv(h), tuple(g)); return a, mul(inv(h), mul(a, h))
count = [0, 0]
for p in primes:
    for m in range(-60, 61):
        if m % p == 0: continue
        k = int((2*m+1) % p == 0)
        a, b = (special if k else generic)(p, m)
        assert sorted(a) == list(range(len(a))) and holds(a, b, m) and mul(a, b) != mul(b, a), (p, m)
        count[k] += 1
print("1. explicit permutations: all relations hold;", count[0], "generic and", count[1], "special cases")

def expA(n):                  # exponent of the alternating group A_n
    e = 1
    for d in range(1, n+1):
        if d % 2 or d+2 <= n: e = e*d//gcd(e, d)
        elif d//2 > 0: e = e*(d//2)//gcd(e, d//2)
    return e
def lam(m): return next(n for n in range(3, 99) if m % expA(n))
def up(m):
    p = next(p for p in primes if m % p)
    return (p if p % 4 == 1 else p+2) if (2*m+1) % p == 0 else p+1
ms = [m for m in range(-60, 61) if m]
found = {}
def ctype(f):
    seen, t = set(), []
    for i in range(len(f)):
        k = 0
        while i not in seen: seen.add(i); i = f[i]; k += 1
        if k: t.append(k)
    return tuple(sorted(t))
for n in range(3, 7):
    cls = {}
    for f in itertools.permutations(range(n)): cls.setdefault(ctype(f), []).append(f)
    left = [m for m in ms if m not in found]
    for c in cls.values():
        a = c[0]
        for b in c:
            if mul(a, b) == mul(b, a): continue
            w, P = word(a, b), None
            pows = [tuple(range(n))]
            while True:
                x = mul(pows[-1], w)
                if x == pows[0]: break
                pows.append(x)
            good = {k for k, x in enumerate(pows) if mul(a, x) == mul(x, b)}
            if good:
                for m in left:
                    if m not in found and m % len(pows) in good: found[m] = n
bad = [m for m in found if not lam(m) <= found[m] <= up(m)] + [m for m in ms if m not in found and up(m) <= 6]
print("2. |m| <= 60: least n:", {n: sum(1 for v in found.values() if v == n) for n in range(3, 7)}, "more than 6:",
      [m for m in ms if m not in found], "outside the bounds:", bad)
print("   exponents of A_n, n = 3..12:", [expA(n) for n in range(3, 13)])
print("   (m, bound below, least n, bound above):", [(m, lam(m), found.get(m, ">6"), up(m)) for m in range(-13, 14) if m])
print("   seconds", round(time.process_time()-T0, 1))
