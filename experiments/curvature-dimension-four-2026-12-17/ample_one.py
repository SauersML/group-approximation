import itertools
import sys
import time
import numpy as np

P = 2147483629
PAIRS = list(itertools.combinations(range(4), 2))
SYM = [(i, j) for i in range(6) for j in range(i, 6)]
SO = PAIRS


def inv(a):
    return pow(int(a) % P, P - 2, P)


def mm(a, b):
    out = np.zeros(a.shape[:-1] + (b.shape[-1],), dtype=np.int64)
    for k in range(b.shape[-2]):
        out = (out + a[..., :, k, None] * b[..., k, None, :] % P) % P
    return out


def wedge(x, y):
    return [(x[i] * y[j] - x[j] * y[i]) % P for i, j in PAIRS]


def prod(u, w):
    return [(u[i] * w[j] + u[j] * w[i]) % P for i, j in SYM]


def rot(k, x):
    i, j = SO[k]
    y = [0, 0, 0, 0]
    y[i] = x[j]
    y[j] = (-x[i]) % P
    return y


def add(u, w):
    return [(a + b) % P for a, b in zip(u, w)]


def rref(m):
    m = m.copy() % P
    piv = []
    r = 0
    for c in range(m.shape[1]):
        nz = np.nonzero(m[r:, c])[0]
        if len(nz) == 0:
            continue
        s = r + int(nz[0])
        if s != r:
            m[[r, s]] = m[[s, r]]
        m[r] = m[r] * inv(m[r, c]) % P
        f = m[:, c].copy()
        f[r] = 0
        idx = np.nonzero(f)[0]
        m[idx] = (m[idx] - f[idx, None] * m[r][None, :] % P) % P
        piv.append(c)
        r += 1
        if r == m.shape[0]:
            break
    return m[:r], piv


def rank(m):
    m = m.copy() % P
    r = 0
    for c in range(m.shape[1]):
        nz = np.nonzero(m[r:, c])[0]
        if len(nz) == 0:
            continue
        s = r + int(nz[0])
        if s != r:
            m[[r, s]] = m[[s, r]]
        row = m[r, c:] * inv(m[r, c]) % P
        m[r, c:] = row
        f = m[r + 1:, c].copy()
        idx = np.nonzero(f)[0]
        if len(idx):
            m[r + 1 + idx, c:] = (m[r + 1 + idx, c:] - f[idx, None] * row[None, :] % P) % P
        r += 1
        if r == m.shape[0]:
            break
    return r


def null(m):
    e, piv = rref(m)
    n = m.shape[1]
    free = [c for c in range(n) if c not in piv]
    out = np.zeros((len(free), n), dtype=np.int64)
    for a, c in enumerate(free):
        out[a, c] = 1
        for b, q in enumerate(piv):
            out[a, q] = (-e[b, c]) % P
    return out


def dets(a):
    a = a.copy() % P
    n = a.shape[-1]
    num = a.shape[0]
    d = np.ones(num, dtype=np.int64)
    ar = np.arange(num)
    for c in range(n):
        s = c + np.argmax(a[:, c:, c] != 0, axis=1)
        sw = s != c
        t = a[ar, s].copy()
        a[ar, s] = a[:, c]
        a[:, c] = t
        d = np.where(sw, (-d) % P, d)
        pv = a[:, c, c].copy()
        d = d * pv % P
        iv = np.array([inv(x) for x in pv], dtype=np.int64)
        row = a[:, c, :] * iv[:, None] % P
        for i in range(c + 1, n):
            a[:, i, :] = (a[:, i, :] - a[:, i, c][:, None] * row % P) % P
    return d


def lam(z, rng):
    out = []
    es = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(i, 4):
            out.append(prod(wedge(z, es[i]), wedge(z, es[j])))
    return np.array(out, dtype=np.int64)


def vec(rng):
    return [int(x) for x in rng.integers(1, P, 4)]


def pair(rng, zero_r):
    gens = np.zeros((9, 21), dtype=np.int64)
    if not zero_r:
        for _ in range(24):
            x, y = vec(rng), vec(rng)
            w = wedge(x, y)
            for k in range(6):
                u = add(wedge(rot(k, x), y), wedge(x, rot(k, y)))
                gens[k] = (gens[k] + np.array(prod(w, u), dtype=np.int64)) % P
    for _ in range(80):
        e, a = vec(rng), vec(rng)
        w = np.array(prod(wedge(e, a), wedge(e, a)), dtype=np.int64)
        for k in range(3):
            gens[6 + k] = (gens[6 + k] + e[k + 1] * w % P) % P
    return gens


def run(name, seed, dim, extra, zero_r):
    rng = np.random.default_rng(seed)
    t0 = time.time()
    basis = [pair(rng, zero_r and i == 0) for i in range(dim)]
    basis = np.array(basis, dtype=np.int64)
    zeta = [1, 0, 0, 0]
    lz = lam(zeta, rng)
    allc = np.array([prod(w, w) for w in (wedge(vec(rng), vec(rng)) for _ in range(40))], dtype=np.int64)
    mult = [np.array(m) for m in itertools.product(range(extra + 1), repeat=dim) if sum(m) == extra]
    total = 1
    for i in range(dim - 1):
        total = total * (9 + extra + dim - 1 - i) // (i + 1)
    npts = total + 20
    pts = rng.integers(0, P, (npts, dim)).astype(np.int64)
    gens = np.zeros((npts, 9, 21), dtype=np.int64)
    for i in range(dim):
        gens = (gens + pts[:, i][:, None, None] * basis[i][None] % P) % P
    mons = np.ones((npts, len(mult)), dtype=np.int64)
    for a, m in enumerate(mult):
        for i in range(dim):
            for _ in range(int(m[i])):
                mons[:, a] = mons[:, a] * pts[:, i] % P
    bian = null(allc)
    assert bian.shape[0] == 1
    cols = []
    dd = []
    for j in range(90):
        xi = vec(rng)
        sub = np.concatenate([lz, lam(xi, rng), bian])
        q = null(sub)
        assert q.shape[0] == 9, q.shape
        mat = mm(gens, q.T)
        dd.append(dets(mat))
    dd = np.array(dd, dtype=np.int64).T
    print(name, "seed", seed, "dim", dim, "extra", extra, "span of determinants", rank(dd), flush=True)
    for j in range(dd.shape[1]):
        cols.append(mons * dd[:, j][:, None] % P)
    big = np.concatenate(cols, axis=1)
    mix = big.shape[1]
    r = rank(big)
    print(name, "matrix", big.shape, "rank", r, "forms", total, "ONTO" if r == total else "not onto", "sec", round(time.time() - t0), flush=True)


if __name__ == "__main__":
    print("prime", P)
    for dim, extra in ((2, 1), (3, 1), (4, 2), (5, 3), (5, 4)):
        run("generic", 11, dim, extra, False)
    run("control", 12, 3, 2, True)
    run("control", 12, 4, 3, True)
    run("generic", 21, 5, 4, False)
    print("COMPLETE")
