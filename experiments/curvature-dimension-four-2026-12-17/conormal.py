import itertools
import sys
import time
import numpy as np

P = int(sys.argv[1])
N = 4
PAIRS = list(itertools.combinations(range(N), 2))
SYM = list(itertools.combinations_with_replacement(range(N), 2))
GAMMA = [(a, k, l) for a in range(N) for k, l in PAIRS]
QUAD = list(itertools.combinations_with_replacement(range(24), 2))
SIGMA = [(d, a, k, l) for d, a in SYM for k, l in PAIRS]
ROWS = [t + p for t in itertools.combinations(range(N), 3) for p in PAIRS]
HALF = (P + 1) // 2
BAS = {}
for k, l in PAIRS:
    x = np.zeros((N, N), dtype=np.int64)
    x[k, l], x[l, k] = 1, -1
    BAS[k, l] = x


def square(x, y, u, v):
    a = (np.outer(x, y) - np.outer(y, x)) % P
    b = (np.outer(u, v) - np.outer(v, u)) % P
    t = np.multiply.outer(a, b) % P
    return (t + t.transpose(2, 3, 0, 1)) % P


def first(r):
    acts = {}
    for key, x in BAS.items():
        t = np.zeros((N,) * 4, dtype=np.int64)
        for slot in range(4):
            t -= np.moveaxis(np.tensordot(x, r, axes=(0, slot)), 0, slot)
        acts[key] = t % P
    out = np.zeros((len(ROWS), len(GAMMA)), dtype=np.int64)
    for p, (a, b, c, i, j) in enumerate(ROWS):
        for q, (x, k, l) in enumerate(GAMMA):
            t = acts[k, l]
            out[p, q] = ((x == a) * t[b, c, i, j] + (x == b) * t[c, a, i, j] + (x == c) * t[a, b, i, j]) % P
    return out


def halves():
    where = {q: i for i, q in enumerate(QUAD)}
    at = {g: i for i, g in enumerate(GAMMA)}
    sig = {s: 300 + i for i, s in enumerate(SIGMA)}
    out = np.zeros((N, N, 6, 360), dtype=np.int64)
    for d, a in itertools.product(range(N), repeat=2):
        for (k, l), x in BAS.items():
            for (k2, l2), y in BAS.items():
                g, h = at[d, k, l], at[a, k2, l2]
                z = -(x @ y - y @ x)
                for s, (m, n) in enumerate(PAIRS):
                    out[d, a, s, where[min(g, h), max(g, h)]] += HALF * int(z[m, n])
            for c in range(N):
                for e, f, sign in ((d, a, 1), (a, d, -1)):
                    if x[c, f]:
                        for s, kl in enumerate(PAIRS):
                            g, h = at[e, k, l], at[(c,) + kl]
                            out[d, a, s, where[min(g, h), max(g, h)]] += HALF * sign * int(x[c, f])
        for s, kl in enumerate(PAIRS):
            out[d, a, s, sig[(min(d, a), max(d, a)) + kl]] += 1
    assert not ((out + out.transpose(1, 0, 2, 3))[:, :, :, :300] % P).any()
    return out % P


HV = halves()


def matrix(r):
    one = first(r)
    where = {q: i for i, q in enumerate(QUAD)}
    top = np.zeros((24 * 24, 360), dtype=np.int64)
    for u in range(24):
        for g in range(24):
            top[u * 24:u * 24 + 24, where[min(u, g), max(u, g)]] = one[:, g]
    low = [one @ HV[d].reshape(24, 360) % P for d in range(N)]
    return np.concatenate([top] + low)


def rank(m):
    m = m.copy() % P
    r = 0
    for c in range(m.shape[1]):
        nz = np.flatnonzero(m[r:, c])
        if len(nz) == 0:
            continue
        s = r + int(nz[0])
        m[[r, s]] = m[[s, r]]
        m[r] = m[r] * pow(int(m[r, c]), P - 2, P) % P
        m[r + 1:, c:] = (m[r + 1:, c:] - m[r + 1:, c][:, None] * m[r, c:][None, :]) % P
        r += 1
        if r == m.shape[0]:
            break
    return r


def eliminate(a):
    a = a.copy()
    num, n = a.shape[0], a.shape[2]
    good = np.ones(num, dtype=bool)
    ar = np.arange(num)
    inv = np.array([0] + [pow(x, P - 2, P) for x in range(1, P)], dtype=a.dtype)
    for c in range(n):
        s = c + np.argmax(a[:, c:, c] != 0, axis=1)
        t = a[ar, s].copy()
        a[ar, s] = a[:, c]
        a[:, c] = t
        good &= a[:, c, c] != 0
        row = a[:, c, c:] * inv[a[:, c, c]][:, None] % P
        a[:, c + 1:, c:] = (a[:, c + 1:, c:] + (P - a[:, c + 1:, c])[:, :, None] * row[:, None, :]) % P
    return good


def null(m):
    m = m.copy() % P
    r, piv = 0, []
    for c in range(m.shape[1]):
        nz = np.flatnonzero(m[r:, c])
        if len(nz) == 0:
            continue
        s = r + int(nz[0])
        m[[r, s]] = m[[s, r]]
        m[r] = m[r] * pow(int(m[r, c]), P - 2, P) % P
        f = m[:, c].copy()
        f[r] = 0
        m = (m - f[:, None] * m[r][None, :]) % P
        piv.append(c)
        r += 1
        if r == m.shape[0]:
            break
    free = [c for c in range(m.shape[1]) if c not in set(piv)]
    out = np.zeros((len(free), m.shape[1]), dtype=np.int64)
    for i, c in enumerate(free):
        out[i, c] = 1
        for j, q in enumerate(piv):
            out[i, q] = -m[j, c] % P
    return out


def lam(z):
    e = np.eye(N, dtype=np.int64)
    return [square(z, e[i], z, e[j]) for i, j in SYM]


def main():
    seconds = float(sys.argv[2])
    rng = np.random.default_rng(100 + P)
    t0 = time.time()
    cs = []
    while len(cs) < 20:
        x, y = rng.integers(0, P, (2, N)).astype(np.int64)
        r = square(x, y, x, y)
        if rank(np.array([c.ravel() for c in cs + [r]])) == len(cs) + 1:
            cs.append(r)
    ms = np.array([matrix(c) for c in cs])
    u = rng.integers(0, P, (366, ms.shape[1])).astype(np.int64)
    small = np.array([u @ m % P for m in ms]).astype(np.int32)
    flat = np.array([c.ravel() for c in cs])
    points = []
    for z in itertools.product(range(P), repeat=N):
        nz = [v for v in z if v]
        if nz and nz[0] == 1:
            points.append(np.array(z, dtype=np.int64))
    lams = np.array([[l.ravel() for l in lam(z)] for z in points])
    sel = []
    for k in range(flat.shape[1]):
        if rank(flat[:, sel + [k]].T) == len(sel) + 1:
            sel.append(k)
        if len(sel) == 20:
            break
    sq = flat[:, sel]
    aug = np.concatenate([sq, np.eye(20, dtype=np.int64)], axis=1)
    for c in range(20):
        s = c + int(np.flatnonzero(aug[c:, c])[0])
        aug[[c, s]] = aug[[s, c]]
        aug[c] = aug[c] * pow(int(aug[c, c]), P - 2, P) % P
        f = aug[:, c].copy()
        f[c] = 0
        aug = (aug - f[:, None] * aug[c][None, :]) % P
    coord = lams[:, :, sel] @ aug[:, 20:] % P
    assert not ((coord @ flat - lams) % P).any()
    print("prime", P, "points", len(points), "ready", round(time.time() - t0), flush=True)
    tried, hits, table = 0, 0, {}
    while time.time() - t0 < seconds:
        co = rng.integers(0, P, (32, 20)).astype(np.int32)
        a = np.tensordot(co, small, axes=(1, 0)) % P
        good = eliminate(a)
        tried += 32
        for i in np.flatnonzero(~good):
            m = np.tensordot(co[i].astype(np.int64), ms, axes=(0, 0)) % P
            ker = null(m)
            if len(ker) == 0:
                continue
            hits += 1
            if len(ker) > 1:
                key = ("corank", len(ker))
                table[key] = table.get(key, 0) + 1
                continue
            left = null(m.T)
            v = np.array([x @ ker[0] % P for x in ms])
            nor = left @ v.T % P
            dim = rank(nor)
            if dim == 0:
                table["codimension", 0] = table.get(("codimension", 0), 0) + 1
                continue
            b, r = [], 0
            for row in nor:
                if rank(np.array(b + [row])) == r + 1:
                    b.append(row)
                    r += 1
                if r == dim:
                    break
            b = np.array(b)
            low = [0, 0]
            for w in coord:
                q = rank(b @ w.T % P)
                if q <= 1:
                    low[q] += 1
            key = ("codimension", dim, "points of rank 0, 1:", tuple(low))
            table[key] = table.get(key, 0) + 1
    print("tried", tried, "bad", hits, "expected for codimension 2, 3:", round(tried / P ** 2, 1), round(tried / P ** 3, 1), flush=True)
    for key in sorted(table, key=str):
        print(table[key], key)
    print("COMPLETE sec", round(time.time() - t0))


if __name__ == "__main__":
    main()
