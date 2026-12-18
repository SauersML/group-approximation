"""Double moves with n >= 3, floats: the numbers in the section "What was tried" of the claim page. One row at rest at a time.
th = chance of a wish for two places.  T = lap time, B = number of busy places, X = m - B waiting jobs, F = steps per time.
lam     : T(m+1) = n(1-lam) + (1+lam)m - lam m(m-1)/T(m) defines lam; in the solvable row it is th for every m
off     : with w = E_m X, (E_m f - E_(m-1) f) / (Cov_m(B,f)/w) - 1 for f = B and f = F; 0 in the solvable row
one row : second difference of R/2 at m, true, and read off from the row with m+1 jobs alone; then (true/one row) - 1
pairs   : largest error of E(pairs of neighbouring empty places) = n - E B - (nm/T - E B)/th
"""
from ring_rows import moves, rest

worst = 0
for th in (.2, .5):
    tail = lambda l: 1.0 if l == 1 else th if l == 2 else 0.0
    for n, M in ((3, 12), (4, 9), (5, 7), (6, 6), (8, 5)):
        T, b, F1, off, near = {}, {}, {}, [], {}
        for m in range(1, M + 1):
            p, T[m] = rest(n, m, tail)
            B = {k: sum(c > 0 for c in k) for k in p}
            F = {k: sum(c * l for x in range(n) if k[x] for _, c, _, l in moves(k, x, tail)) for k in p}
            E = lambda f: sum(p[k] * f(k) for k in p)
            b[m], F1[m] = E(lambda k: B[k]), E(lambda k: F[k])
            pairs = E(lambda k: sum(k[x] == 0 == k[(x + 1) % n] for x in range(n)))
            worst = max(worst, abs(pairs - (n - b[m] - (n * m / T[m] - b[m]) / th)))
            half = lambda m, h: (n + m - 1) * h / (n * m)
            if m > 1:
                w = m - b[m]
                off.append([(y[m] - y[m - 1]) / (E(lambda k: (B[k] - b[m]) * f[k]) / w) - 1 for y, f in ((b, B), (F1, F))])
            if m > 2:
                X = lambda k: m - B[k]
                h1 = E(lambda k: X(k) * F[k]) / E(X)
                h2 = E(lambda k: X(k) * (X(k) - 1) * F[k]) / E(lambda k: X(k) * (X(k) - 1))
                near[m - 1] = half(m, F1[m]) + half(m - 2, h2) - 2 * half(m - 1, h1)
        R = {m: half(m, F1[m]) for m in F1}
        true = {m: R[m + 1] + R[m - 1] - 2 * R[m] for m in near}
        lam = [(n + m - T[m + 1]) / (n - m + m * (m - 1) / T[m]) for m in range(1, M)]
        f = lambda z, s="%.4f": " ".join(s % v for v in z)
        print(f"th={th} n={n} m up to {M}\n  lam            {f(lam)}\n  off, f = B     {f([o[0] for o in off], '%+.4f')}"
              f"\n  off, f = F     {f([o[1] for o in off], '%+.4f')}\n  true           {f(true.values(), '%.6f')}"
              f"\n  one row        {f(near.values(), '%.6f')}\n  true/one row-1 {f([true[m] / near[m] - 1 for m in near], '%+.3f')}")
print("pairs, largest error", worst)
