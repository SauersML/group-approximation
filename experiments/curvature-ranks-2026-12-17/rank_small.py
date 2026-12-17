import hashlib
import itertools
import signal
import sys
import time

import numpy as np

P = 2147483629


def entry(*key):
    return int.from_bytes(hashlib.sha256(" ".join(map(str, key)).encode()).digest()[:8], "big") % P


def digest(*arrays):
    h = hashlib.sha256()
    for a in arrays:
        h.update(np.ascontiguousarray(a, dtype="<i8").tobytes())
    return h.hexdigest()[:16]


class Space:
    def __init__(self, weights):
        self.w = list(weights)
        self.n = len(self.w)
        r = range(self.n)
        self.neg = [self.w.index(-x) for x in self.w]
        self.cols = [(x, a, b) for x in r for a, b in itertools.combinations(r, 2)]
        self.rows = [t + p for t in itertools.combinations(r, 3) for p in itertools.combinations(r, 2)]
        g = np.zeros((self.n,) * 4, dtype=np.int64)
        for b, c in itertools.product(r, r):
            g[b, c, self.neg[b], self.neg[c]] += 1
            g[b, c, self.neg[c], self.neg[b]] -= 1
        for a, b in itertools.combinations(r, 2):
            for key in itertools.product(r, repeat=4):
                assert self.act(g, a, b, key) == 0

    def total(self, key):
        return sum(self.w[i] for i in key)

    def act(self, r, a, b, key):
        out = 0
        for slot in range(4):
            if key[slot] == b:
                out -= int(r[key[:slot] + (self.neg[a],) + key[slot + 1:]])
            elif key[slot] == a:
                out += int(r[key[:slot] + (self.neg[b],) + key[slot + 1:]])
        return out

    def curvature(self, tag, m=None):
        n, u = self.n, {}
        pairs = list(itertools.combinations_with_replacement(range(n), 2))
        for x, y in itertools.product(pairs, pairs):
            if m is None or self.total(x + y) == m:
                u[x, y] = entry("U", tag, *x, *y)

        def f(b, i, c, j):
            return u.get(((min(b, i), max(b, i)), (min(c, j), max(c, j))), 0)
        r = np.zeros((n,) * 4, dtype=np.int64)
        for b, c, i, j in itertools.product(range(n), repeat=4):
            r[b, c, i, j] = (f(b, i, c, j) + f(c, j, b, i) - f(b, j, c, i) - f(c, i, b, j)) % P
        assert r.any()
        assert not ((r + r.transpose(1, 0, 2, 3)) % P).any()
        assert not ((r - r.transpose(2, 3, 0, 1)) % P).any()
        assert not ((r + r.transpose(1, 2, 0, 3) + r.transpose(2, 0, 1, 3)) % P).any()
        return r

    def derivative(self, tag):
        n, t = self.n, {}
        for x in itertools.combinations_with_replacement(range(n), 3):
            for y in itertools.combinations_with_replacement(range(n), 2):
                t[x, y] = entry("T", tag, *x, *y)

        def f(a, b, i, c, j):
            return t[tuple(sorted((a, b, i))), (min(c, j), max(c, j))]
        s = np.zeros((n,) * 5, dtype=np.int64)
        for a, b, c, i, j in itertools.product(range(n), repeat=5):
            s[a, b, c, i, j] = (f(a, b, i, c, j) + f(a, c, j, b, i) - f(a, b, j, c, i) - f(a, c, i, b, j)) % P
        assert not ((s + s.transpose(0, 2, 1, 3, 4)) % P).any()
        assert not ((s - s.transpose(0, 3, 4, 1, 2)) % P).any()
        assert not ((s + s.transpose(0, 2, 3, 1, 4) + s.transpose(0, 3, 1, 2, 4)) % P).any()
        assert not ((s + s.transpose(1, 2, 0, 3, 4) + s.transpose(2, 0, 1, 3, 4)) % P).any()
        return s

    def x_matrix(self, r, rows, cols):
        out = np.zeros((len(rows), len(cols)), dtype=np.int64)
        for p, (a, b, c, i, j) in enumerate(rows):
            for q, (x, k, l) in enumerate(cols):
                v = 0
                if x == a:
                    v += self.act(r, k, l, (b, c, i, j))
                if x == b:
                    v += self.act(r, k, l, (c, a, i, j))
                if x == c:
                    v += self.act(r, k, l, (a, b, i, j))
                out[p, q] = v % P
        return out


def eliminate(vectors, width):
    piv, used = {}, []
    for at, v in enumerate(vectors):
        v = v % P
        while True:
            nz = np.flatnonzero(v)
            if len(nz) == 0:
                break
            c = int(nz[0])
            if c in piv:
                v = (v - v[c] * piv[c]) % P
            else:
                piv[c] = v * pow(int(v[c]), -1, P) % P
                used.append(at)
                break
        if len(piv) == width:
            break
    return used


def rank(m):
    return len(eliminate(m, m.shape[1]))


def monomials(nv, deg):
    if nv == 1:
        return [(deg,)]
    return [(a,) + rest for a in range(deg, -1, -1) for rest in monomials(nv - 1, deg - a)]


def onto(ms, k):
    q, (nr, nc) = len(ms), ms[0].shape
    high = {m: i for i, m in enumerate(monomials(q, k + 1))}

    def vectors():
        for m in monomials(q, k):
            at = [high[m[:s] + (m[s] + 1,) + m[s + 1:]] * nc for s in range(q)]
            for r in range(nr):
                v = np.zeros(nc * len(high), dtype=np.int64)
                for s in range(q):
                    v[at[s]:at[s] + nc] = ms[s][r]
                yield v
    return len(eliminate(vectors(), nc * len(high))) == nc * len(high)


def spans(n, weights, dims, kmax):
    sp, good = Space(weights), 0
    top = 3 * max(weights)
    for m in sorted(dims):
        rs = [sp.curvature("span %d %d %d" % (n, m, q), m) for q in range(dims[m])]
        degrees, sizes, ok = [], [], True
        for nu in range(-top, top + 1):
            cols = [c for c in sp.cols if sp.total(c) == nu]
            rows = [r for r in sp.rows if sp.total(r) == nu + m]
            if not cols:
                continue
            ms = [sp.x_matrix(r, rows, cols) for r in rs]
            sizes.append(len(cols))
            found = None
            if len(rows) >= len(cols):
                for k in range(1 if len(rs) == 1 else kmax + 1):
                    if onto(ms, k):
                        found = k
                        break
            degrees.append(found)
            ok = ok and found is not None
        assert sum(sizes) == n * n * (n - 1) // 2
        good += 2 * dims[m] if ok else 0
        print("n=%d weight=%d dim=%d p=%d unknowns=%s degrees=%s tensors=%s %s"
              % (n, m, dims[m], P, sizes, degrees, digest(*rs), "good" if ok else "NOT good"), flush=True)
    print("n=%d E=0: codimension at least %d, needed %d: %s"
          % (n, good, n + 1, "enough" if good > n else "NOT enough"), flush=True)


def restricted(sp, r, h):
    cols = [c for c in sp.cols if c[0] in h]
    rows = [q for q in sp.rows if q[0] in h and q[1] in h and q[2] in h]
    return rank(sp.x_matrix(r, rows, cols))


def restrictions(n, weights, size, ms):
    sp = Space(weights)
    for m in ms:
        r = sp.curvature("restriction %d %d" % (n, m), m)
        out = []
        for h in itertools.combinations(range(n), size):
            gone = tuple(sp.w[i] for i in range(n) if i not in h)
            out.append((gone, restricted(sp, r, h)))
        print("n=%d weight=%d dim H=%d tensors=%s least=%d ranks (missing vectors: rank) %s"
              % (n, m, size, digest(r), min(k for _, k in out),
                 " ".join("%s:%d" % (",".join(map(str, g)), k) for g, k in out)), flush=True)


def e_images(sp, s, k, x):
    out = np.zeros(len(sp.rows), dtype=np.int64)
    for p, (a, b, c, i, j) in enumerate(sp.rows):
        v = 0
        if x == a:
            v += int(s[k, b, c, i, j])
        if x == b:
            v += int(s[k, c, a, i, j])
        if x == c:
            v += int(s[k, a, b, i, j])
        out[p] = v % P
    return out


def rho(n, maps, count):
    sp = Space([x for x in range(-(n // 2), n // 2 + 1) if x or n % 2])
    images = {name: [] for name in maps}
    for q in range(count):
        s = sp.derivative("rho %d %d" % (n, q))
        for name, e in maps.items():
            images[name].append(sum(e_images(sp, s, k, x) for x, k in e) % P)
    for name in maps:
        print("n=%d E=%s: rank of S -> beta(S o E) at least %d" % (n, name, rank(np.array(images[name]))), flush=True)


def pencil():
    n, k = 5, 74
    sp, ms, tensors = Space([-2, -1, 0, 1, 2]), [], []
    for q in range(2):
        r, s = sp.curvature("pencil %d" % q), sp.derivative("pencil %d" % q)
        e = [e_images(sp, s, k0, x) for k0 in range(n) for x in range(n)]
        assert not (sum(e[x * n + x] for x in range(n)) % P).any()
        ms.append(np.concatenate([np.array(e[1:]).T, sp.x_matrix(r, sp.rows, sp.cols)], axis=1))
        tensors += [r, s]
    keep = eliminate(np.concatenate(ms, axis=1), 2 * ms[0].shape[1])
    ms = [m[keep] for m in ms]
    print("n=5 pencil: equations=%d unknowns=%d degree=%d tensors=%s %s"
          % (*ms[0].shape, k, digest(*tensors), "onto" if onto(ms, k) else "NOT onto"), flush=True)


def main():
    signal.alarm(2400)
    start = time.time()
    assert all(P % d for d in range(2, 46342))
    print("python %s numpy %s p=%d" % (sys.version.split()[0], np.__version__, P), flush=True)
    for what in sys.argv[1:]:
        if what == "4":
            spans(4, [-2, -1, 1, 2], {1: 1, 2: 1}, 6)
        elif what == "7":
            spans(7, [-3, -2, -1, 0, 1, 2, 3], {1: 3, 2: 2, 3: 1}, 9)
        elif what == "8":
            spans(8, [-4, -3, -2, -1, 1, 2, 3, 4], {1: 1, 2: 2, 3: 2, 4: 2}, 9)
        elif what == "rest":
            rho(5, {"2+1+1+1": [(0, 1)], "2+2+1": [(0, 1), (2, 3)], "3+2": [(0, 1), (1, 2), (3, 4)],
                    "projection": [(0, 0), (1, 1)]}, 90)
            rho(6, {"2+2+1+1": [(0, 1), (2, 3)]}, 170)
            restrictions(5, [-2, -1, 0, 1, 2], 3, [1, 2])
            restrictions(5, [-2, -1, 0, 1, 2], 4, [-4, -3, -2, -1, 0, 1, 2, 3, 4])
            restrictions(6, [-3, -2, -1, 1, 2, 3], 5, [1, 2, 3, 4])
            pencil()
        else:
            sys.exit("unknown part " + what)
        print("part %s done, seconds=%.1f" % (what, time.time() - start), flush=True)


if __name__ == "__main__":
    main()
