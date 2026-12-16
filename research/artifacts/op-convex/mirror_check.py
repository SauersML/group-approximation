#!/usr/bin/env python3
"""Evidence, not proof, for op-kalai-mirror-polytopes (standard library only).

Part 1: number of words in {a,b,c}^m in which neither a nor c is a majority
        (plus the balanced words a^(m/2) c^(m/2) counted twice when m is even)
        against 3^(m-1), and against the exact face number of conv(+-e_i) in
        R^m/(1,..,1), counted from its supporting functionals.
Part 2: random polytopes P invariant under W = product of symmetric groups and
        under -1.  For every allowed N we look for a point z of the cone C_N
        whose nearest point x in P and y = z - x have x_a*y_a > 0 for all a in N.
        The nearest point is found by Wolfe's algorithm with a sorting oracle.
Part 3: controls in which the pair must be missing: a simplex (not centrally
        symmetric), and the pair {1,2} for conv(+-e_i), m = 6.
"""
import itertools, math, random, sys

EPS = 1e-9


def words(m):
    c = 0
    for k in range(m + 1):
        for l in range(m + 1 - k):
            w = math.factorial(m) // (math.factorial(k) * math.factorial(l)
                                      * math.factorial(m - k - l))
            if 2 * k < m and 2 * l < m:
                c += w
    if m % 2 == 0:
        c += math.comb(m, m // 2)
    return c


def cross_faces(m):
    """faces of conv(+-e_i) mod (1..1): pairs (A,C) = argmax, argmin of c, sum c=0
    with max = -min = 1.  Realisable iff the rest can balance the sum."""
    n = 1                                   # the polytope itself
    for k in range(m + 1):
        for l in range(m + 1 - k):
            if k + l == 0:
                continue
            r = m - k - l                   # free entries, each in (-1,1)
            ok = (k == l) if r == 0 else abs(k - l) < r
            if ok:
                n += math.factorial(m) // (math.factorial(k)
                     * math.factorial(l) * math.factorial(r))
    return n


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


class Poly:
    """W-invariant hull; blocks ms = sizes m_i; gens = vectors; sym adds -gens"""
    def __init__(self, ms, gens, sym=True):
        self.ms = ms
        self.cut = [0]
        for m in ms:
            self.cut.append(self.cut[-1] + m)
        self.g = []
        for v in gens:
            for s in ((1, -1) if sym else (1,)):
                w = []
                for i in range(len(ms)):
                    w += sorted((s * t for t in v[self.cut[i]:self.cut[i + 1]]),
                                reverse=True)
                self.g.append(w)

    def oracle(self, y):
        """a vertex maximising y; y is decreasing in every block"""
        return max(self.g, key=lambda w: dot(w, y))


def project(vec, parts):
    out = []
    p = 0
    for size in parts:
        a = sum(vec[p:p + size]) / size
        out += [a] * size
        p += size
    return out


def solve(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        q = max(range(c, n), key=lambda r: abs(M[r][c]))
        if abs(M[q][c]) < 1e-13:
            return None
        M[c], M[q] = M[q], M[c]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * t for x, t in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def nearest(P, z, parts):
    """nearest point of P to z (z constant on parts): Wolfe's algorithm for
    the hull of the vertices, all averaged over the parts and shifted by z"""
    def lmo(d):                              # maximise d over P, averaged
        e = []
        # d may fail to be decreasing in a block: sort parts of each block
        idx = []
        p = 0
        pos = 0
        for i, m in enumerate(P.ms):
            blk = []
            while p < P.cut[i + 1]:
                blk.append((d[p], p, parts[pos]))
                p += parts[pos]
                pos += 1
            blk.sort(key=lambda t: -t[0])
            idx.append(blk)
        best = None
        for w in P.g:
            v = [0.0] * len(d)
            p = 0
            for blk in idx:
                for _, start, size in blk:
                    a = sum(w[p:p + size]) / size
                    for j in range(size):
                        v[start + j] = a
                    p += size
            s = dot(v, d)
            if best is None or s > best[0] + 1e-15:
                best = (s, v)
        return best[1]
    x = lmo(z)
    S = [[a - b for a, b in zip(x, z)]]
    lam = [1.0]
    cur = S[0][:]
    for _ in range(400):
        d = [-t for t in cur]
        v = [a - b for a, b in zip(lmo(d), z)]
        if dot(cur, cur) - dot(cur, v) < 1e-11 * (1 + dot(cur, cur)):
            break
        if any(max(abs(a - b) for a, b in zip(v, s)) < 1e-12 for s in S):
            break
        S.append(v)
        lam.append(0.0)
        while True:
            n = len(S)
            A = [[1 + dot(S[i], S[j]) for j in range(n)] for i in range(n)]
            mu = solve(A, [1.0] * n)
            if mu is None:
                return None
            t = sum(mu)
            mu = [q / t for q in mu]
            if min(mu) > 1e-12:
                lam = mu
                break
            th = min(lam[i] / (lam[i] - mu[i]) for i in range(n)
                     if mu[i] <= 1e-12 and lam[i] - mu[i] > 1e-15)
            lam = [(1 - th) * a + th * b for a, b in zip(lam, mu)]
            keep = [i for i in range(n) if lam[i] > 1e-12]
            S = [S[i] for i in keep]
            lam = [lam[i] for i in keep]
        cur = [sum(l * s[j] for l, s in zip(lam, S)) for j in range(len(z))]
    return [a + b for a, b in zip(cur, z)]


def has_full(P, N, rng, tries):
    """N = tuple of tuples of cut positions, one per block"""
    parts = []
    walls = []
    for i, Ni in enumerate(N):
        c = [0] + list(Ni) + [P.ms[i]]
        parts += [b - a for a, b in zip(c, c[1:])]
        walls += [P.cut[i] + a for a in Ni]
    R = 1.01 * max(math.sqrt(dot(g, g)) for g in P.g)
    for t in range(tries):
        z = [0.0] * P.cut[-1]
        co = [rng.expovariate(1.0) ** rng.choice((1, 1, 3)) for _ in walls]
        s = sum(co)
        q = 0
        for i, Ni in enumerate(N):
            m = P.ms[i]
            for a in Ni:
                f = R * co[q] / s
                q += 1
                for j in range(m):
                    z[P.cut[i] + j] += f * ((1 if j < a else 0) - a / m)
        # z on the sphere of radius R (sometimes 3R), so z is outside P
        f = R * rng.choice((1, 1, 3)) / math.sqrt(dot(z, z))
        z = [f * q for q in z]
        x = nearest(P, z, parts)
        if x is None:
            continue
        y = [a - b for a, b in zip(z, x)]
        if all((x[w - 1] - x[w]) > 1e-6 * R and (y[w - 1] - y[w]) > 1e-6 * R
               for w in walls):
            return t + 1
    return 0


def allowed(m):
    out = [()] + [(k,) for k in range(1, m)]
    for k in range(1, m):
        for l in range(1, m):
            if 2 * k < m and 2 * l < m:
                out.append((k, m - l))
    return out


def rand_gens(ms, rng):
    gens = []
    for _ in range(rng.choice((1, 1, 2, 3))):
        v = []
        for m in ms:
            kind = rng.randrange(4)
            if kind == 0:
                b = [rng.gauss(0, 1) for _ in range(m)]
            elif kind == 1:
                k = rng.randrange(1, m)
                b = [1.0] * k + [0.0] * (m - k)
            elif kind == 2:
                k = rng.randrange(1, m)
                b = [-1.0] * k + [0.0] * (m - k)
            else:
                b = [float(rng.randrange(-2, 3)) for _ in range(m)]
            a = sum(b) / m
            f = rng.choice((0.3, 1.0, 1.0, 3.0))
            v += [f * (t - a) for t in b]
        gens.append(v)
    return gens


def spans(ms, gens):
    p = 0
    for m in ms:
        if all(max(abs(t) for t in g[p:p + m]) < 1e-9 for g in gens):
            return False
        p += m
    return True


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 12.0
    print("part 1: m, words, cross-polytope image, 3^(m-1)")
    for m in range(2, 31):
        w = words(m)
        assert w == cross_faces(m), m
        assert w >= 3 ** (m - 1) and (w == 3 ** (m - 1)) == (m in (2, 4)), m
        if m < 10:
            print("  ", m, w, cross_faces(m), 3 ** (m - 1))
    print("   checked for m = 2..30")
    import time
    t0 = time.process_time()
    rng = random.Random(seed)
    shapes = [(3, 3), (5,), (3, 3, 3), (4, 3), (5, 3), (6,), (7,), (5, 5),
              (3, 3, 2), (6, 3)]
    done = tested = worst = 0
    miss = []
    while time.process_time() - t0 < budget:
        ms = rng.choice(shapes)
        gens = rand_gens(ms, rng)
        if not spans(ms, gens):
            continue
        P = Poly(ms, gens)
        Ns = [N for N in itertools.product(*[allowed(m) for m in ms])
              if any(N)]
        rng.shuffle(Ns)
        for N in Ns[:12]:
            t = has_full(P, N, rng, 400) or has_full(P, N, rng, 20000)
            tested += 1
            worst = max(worst, t)
            if not t:
                miss.append((ms, gens, N))
        done += 1
    print("part 2: polytopes", done, "types N tested", tested, "missing",
          len(miss), "most tries needed", worst)
    for q in miss[:5]:
        print("   MISSING", q)
    simplex = Poly((3,), [[2 / 3, -1 / 3, -1 / 3]], sym=False)
    six = Poly((6,), [[5 / 6] + [-1 / 6] * 5])
    print("part 3: controls, 0 = never found:",
          has_full(simplex, ((1, 2),), rng, 300),
          has_full(six, ((1, 2),), rng, 300),
          "and found:", has_full(six, ((1, 4),), rng, 300))


main()
