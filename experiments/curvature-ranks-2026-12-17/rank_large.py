import hashlib
import itertools
import os
import signal
import sys
import time

os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")

import numpy as np

P = 251
B = 512
F = np.float32
FP, FI = F(P), F(1.0 / P)


def reduce(x):
    q = x * FI
    np.rint(q, out=q)
    q *= FP
    x -= q
    return x


def centred(x):
    return ((np.asarray(x) + P // 2) % P - P // 2).astype(np.int8)


def solve(low, rhs):
    s = low.shape[0]
    if s == 1:
        return
    h = s // 2
    solve(low[:h, :h], rhs[:h])
    rhs[h:] = reduce(rhs[h:] - low[h:, :h] @ rhs[:h])
    solve(low[h:, h:], rhs[h:])


def factor(w, lo, hi, order):
    if hi - lo == 1:
        nz = np.flatnonzero(w[lo:, lo])
        if len(nz) == 0:
            return False
        r = lo + int(nz[0])
        if r != lo:
            w[[lo, r]] = w[[r, lo]]
            order[[lo, r]] = order[[r, lo]]
        inv = pow(int(w[lo, lo]) % P, -1, P)
        inv = inv - P if inv > P // 2 else inv
        w[lo + 1:, lo] = reduce(w[lo + 1:, lo] * F(inv))
        return True
    mid = (lo + hi) // 2
    if not factor(w, lo, mid, order):
        return False
    top = w[lo:mid, mid:hi].copy()
    solve(w[lo:mid, lo:mid], top)
    w[lo:mid, mid:hi] = top
    w[mid:, mid:hi] = reduce(w[mid:, mid:hi] - w[mid:, lo:mid] @ top)
    return factor(w, mid, hi, order)


def full_column_rank(a):
    nr, nc = a.shape
    if nr < nc:
        return False
    for j0 in range(0, nc, B):
        j1 = min(j0 + B, nc)
        w = a[j0:, j0:j1].astype(F)
        order = np.arange(nr - j0)
        if not factor(w, 0, j1 - j0, order):
            return False
        if j1 == nc:
            return True
        moved = np.flatnonzero(order != np.arange(nr - j0))
        a[j0 + moved, j1:] = a[j0 + order[moved], j1:]
        top = a[j0:j1, j1:].astype(F)
        solve(w[:j1 - j0], top)
        for r0 in range(j1, nr, 1024):
            r1 = min(r0 + 1024, nr)
            a[r0:r1, j1:] = reduce(a[r0:r1, j1:].astype(F) - w[r0 - j0:r1 - j0] @ top)
    return True


def rank(m):
    m, r = np.array(m, dtype=np.int64) % P, 0
    for c in range(m.shape[1]):
        nz = np.flatnonzero(m[r:, c])
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        m[[r, k]] = m[[k, r]]
        m[r] = m[r] * pow(int(m[r, c]), -1, P) % P
        m[r + 1:] = (m[r + 1:] - np.outer(m[r + 1:, c], m[r])) % P
        r += 1
        if r == m.shape[0]:
            break
    return r


def independent_rows(m):
    piv, used = {}, []
    for at, v in enumerate(np.array(m, dtype=np.int64) % P):
        while v.any():
            c = int(np.flatnonzero(v)[0])
            if c not in piv:
                piv[c] = v * pow(int(v[c]), -1, P) % P
                used.append(at)
                break
            v = (v - v[c] * piv[c]) % P
    return used


def entry(*key):
    return int.from_bytes(hashlib.sha256(" ".join(map(str, key)).encode()).digest()[:8], "big") % P


def character(key, group):
    q = 0
    for i in key:
        q ^= 1 << group[i]
    return q


def curvature(n, tag, group, chi):
    u = {}
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    for x, y in itertools.product(pairs, pairs):
        if character(x + y, group) == chi:
            u[x, y] = entry("L", tag, *x, *y)

    def f(b, i, c, j):
        return u.get(((min(b, i), max(b, i)), (min(c, j), max(c, j))), 0)
    r = np.zeros((n,) * 4, dtype=np.int64)
    for b, c, i, j in itertools.product(range(n), repeat=4):
        r[b, c, i, j] = (f(b, i, c, j) + f(c, j, b, i) - f(b, j, c, i) - f(c, i, b, j)) % P
    assert not ((r + r.transpose(1, 0, 2, 3)) % P).any()
    assert not ((r - r.transpose(2, 3, 0, 1)) % P).any()
    assert not ((r + r.transpose(1, 2, 0, 3) + r.transpose(2, 0, 1, 3)) % P).any()
    return r


def act(r, a, b, key):
    out = 0
    for slot in range(4):
        if key[slot] == b:
            out -= int(r[key[:slot] + (a,) + key[slot + 1:]])
        elif key[slot] == a:
            out += int(r[key[:slot] + (b,) + key[slot + 1:]])
    return out


def x_matrix(r, rows, cols):
    out = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for p, (a, b, c, i, j) in enumerate(rows):
        for q, (x, k, l) in enumerate(cols):
            v = 0
            if x == a:
                v += act(r, k, l, (b, c, i, j))
            if x == b:
                v += act(r, k, l, (c, a, i, j))
            if x == c:
                v += act(r, k, l, (a, b, i, j))
            out[p, q] = v % P
    return out


def monomials(nv, deg):
    if nv == 1:
        return [(deg,)]
    return [(a,) + rest for a in range(deg, -1, -1) for rest in monomials(nv - 1, deg - a)]


def degree(n, group, chis, k, seed, first, last):
    rows = [t + p for t in itertools.combinations(range(n), 3) for p in itertools.combinations(range(n), 2)]
    cols = [(x, a, b) for x in range(n) for a, b in itertools.combinations(range(n), 2)]
    rs = [curvature(n, "%d %s %d" % (n, seed, s), group, chi) for s, chi in enumerate(chis)]
    h = hashlib.sha256(b"".join(r.astype("<i8").tobytes() for r in rs)).hexdigest()[:16]
    ms = [x_matrix(r, rows, cols) for r in rs]
    keep = independent_rows(np.concatenate(ms, axis=1))
    rows, ms = [rows[i] for i in keep], [m[keep] for m in ms]
    name = "n=%d groups=%s characters=%s seed=%s k=%d p=%d" % (n, group, chis, seed, k, P)
    ranks = [rank(m) for m in ms]
    print("%s tensors=%s equations=%d unknowns=%d single ranks=%s" % (name, h, len(rows), len(cols), ranks), flush=True)
    if min(ranks) < len(cols):
        print("%s: a single tensor is bad, stop" % name, flush=True)
        return
    rq = np.array([character(r, group) for r in rows])
    cq = np.array([character(c, group) for c in cols])
    for m, chi in zip(ms, chis):
        assert not m[(rq[:, None] ^ cq[None, :]) != chi].any()
    ms = [centred(m) for m in ms]
    q = len(chis)

    def mono_char(m):
        c = 0
        for e, chi in zip(m, chis):
            c ^= chi if e % 2 else 0
        return c
    low = [(m, mono_char(m)) for m in monomials(q, k)]
    high = [(m, mono_char(m)) for m in monomials(q, k + 1)]
    classes = sorted({int(c) ^ x for c in set(cq.tolist()) for _, x in high})
    done, good, columns = 0, 0, 0
    for cl in classes[first:last]:
        start, off, nc = time.time(), {}, 0
        for m, x in high:
            off[m] = nc
            nc += int(np.count_nonzero(cq == cl ^ x))
        nr = sum(int(np.count_nonzero(rq == cl ^ x)) for _, x in low)
        a, at = np.zeros((nr, nc), dtype=np.int8), 0
        for m, x in low:
            rr = np.flatnonzero(rq == cl ^ x)
            for s in range(q):
                cc = np.flatnonzero(cq == cl ^ x ^ chis[s])
                if len(rr) and len(cc):
                    up = off[m[:s] + (m[s] + 1,) + m[s + 1:]]
                    a[at:at + len(rr), up:up + len(cc)] = ms[s][np.ix_(rr, cc)]
            at += len(rr)
        ok = full_column_rank(a)
        del a
        done, good, columns = done + 1, good + ok, columns + nc
        print("%s class=%d rows=%d columns=%d %s seconds=%.1f"
              % (name, cl, nr, nc, "onto" if ok else "NOT onto", time.time() - start), flush=True)
    whole = done == len(classes)
    assert not whole or columns == len(cols) * len(high)
    print("%s: %d of %d classes onto, all classes %d%s"
          % (name, good, done, len(classes), ", COMPLETE" if whole and good == done else ""), flush=True)


def selftest():
    for nr, nc, r in ((900, 700, 700), (900, 700, 699), (1500, 1100, 1100), (1500, 1100, 1099), (40, 40, 40)):
        g = np.random.default_rng(nr + r)
        left, right = np.tril(g.integers(0, P, (nr, r))), np.triu(g.integers(0, P, (r, nc)))
        np.fill_diagonal(left, 1)
        np.fill_diagonal(right, 1)
        m = (left @ right) % P
        m = m[g.permutation(nr)][:, g.permutation(nc)]
        assert full_column_rank(centred(m)) == (r == nc)
    print("selftest passed", flush=True)


CASES = {
    "control": (5, (0, 1, 2, 3, 4), (0, 0), 24),
    "six": (6, (0, 0, 1, 1, 2, 2), (0, 0, 3, 3, 6, 6, 5), 4),
    "five": (5, (0, 0, 1, 2, 3), (0, 3, 5, 9, 6, 10), 10),
}


def main():
    signal.alarm(2400)
    print("python %s numpy %s p=%d" % (sys.version.split()[0], np.__version__, P), flush=True)
    selftest()
    n, group, chis, k = CASES[sys.argv[1]]
    k = k if len(sys.argv) < 3 else int(sys.argv[2])
    seed = "a" if len(sys.argv) < 4 else sys.argv[3]
    first, last = (0, 1 << 10) if len(sys.argv) < 6 else (int(sys.argv[4]), int(sys.argv[5]))
    degree(n, group, chis, k, seed, first, last)


if __name__ == "__main__":
    main()
