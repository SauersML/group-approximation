import itertools
import time
import numpy as np

P = 1000003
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


def dets(a):
    a = a.copy() % P
    num, n = a.shape[0], a.shape[1]
    d = np.ones(num, dtype=np.int64)
    ar = np.arange(num)
    for c in range(n):
        s = c + np.argmax(a[:, c:, c] != 0, axis=1)
        t = a[ar, s].copy()
        a[ar, s] = a[:, c]
        a[:, c] = t
        d = np.where(s != c, -d, d) % P
        pv = a[:, c, c].copy()
        d = d * pv % P
        iv = np.array([pow(int(x), P - 2, P) for x in pv], dtype=np.int64)
        row = a[:, c, c:] * iv[:, None] % P
        a[:, c + 1:, c:] = (a[:, c + 1:, c:] - a[:, c + 1:, c][:, :, None] * row[:, None, :]) % P
    return d


def interpolate(ys):
    n = len(ys)
    co = [int(y) for y in ys]
    for j in range(1, n):
        iv = pow(j, P - 2, P)
        for i in range(n - 1, j - 1, -1):
            co[i] = (co[i] - co[i - 1]) * iv % P
    poly = np.zeros(n, dtype=np.int64)
    for j in range(n - 1, -1, -1):
        up = np.zeros(n, dtype=np.int64)
        up[1:] = poly[:-1]
        poly = (up - j * poly) % P
        poly[0] = (poly[0] + co[j]) % P
    return trim([int(x) for x in poly])


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def gcd(f, g):
    f, g = f[:], g[:]
    while g:
        iv = pow(g[-1], P - 2, P)
        ga = np.array(g, dtype=np.int64)
        fa = np.array(f, dtype=np.int64)
        while len(fa) >= len(ga):
            q = int(fa[-1]) * iv % P
            k = len(fa) - len(ga)
            fa[k:] = (fa[k:] - q * ga) % P
            fa = np.array(trim([int(x) for x in fa]), dtype=np.int64)
            if len(fa) == 0:
                break
        f, g = g, [int(x) for x in fa]
    iv = pow(f[-1], P - 2, P)
    return [x * iv % P for x in f]


def line(name, r0, r1, rng):
    t0 = time.time()
    m0, m1 = matrix(r0), matrix(r1)
    print(name, "rank at 0:", rank(m0), "rank of the direction:", rank(m1), "rank at 1:", rank((m0 + m1) % P), flush=True)
    polys = []
    for _ in range(3):
        u = rng.integers(0, P, (360, m0.shape[0])).astype(np.int64)
        a, b = u @ m0 % P, u @ m1 % P
        ys = []
        for start in range(0, 361, 19):
            ss = np.arange(start, min(361, start + 19), dtype=np.int64)
            ys += [int(v) for v in dets((a[None] + ss[:, None, None] * b[None]) % P)]
        polys.append(interpolate(ys))
        if not polys[-1]:
            print(name, "a minor is 0 on the whole line", flush=True)
            return
        if len(polys) > 1:
            g = gcd(polys[-2], polys[-1]) if len(polys) == 2 else gcd(g, polys[-1])
            if len(g) == 1:
                break
    print(name, "degrees of minors", [len(f) - 1 for f in polys], "degree of gcd", len(g) - 1, "gcd at 0 is", g[0],
          "NO BAD POINT" if len(g) == 1 else "bad points", "sec", round(time.time() - t0), flush=True)


def general(rng):
    r = np.zeros((N,) * 4, dtype=np.int64)
    for _ in range(24):
        x, y = rng.integers(0, P, (2, N)).astype(np.int64)
        r = (r + square(x, y, x, y)) % P
    return r


def wave(z, rng):
    r = np.zeros((N,) * 4, dtype=np.int64)
    for _ in range(8):
        y = rng.integers(0, P, N).astype(np.int64)
        r = (r + square(z, y, z, y)) % P
    return r


def main():
    print("prime", P, "numpy", np.__version__, flush=True)
    rng = np.random.default_rng(3)
    z = np.array([1, 0, 0, 0], dtype=np.int64)
    w = rng.integers(0, P, N).astype(np.int64)
    line("control: starts at a wave", wave(w, rng), general(rng), rng)
    line("slice 1", general(rng), wave(z, rng), rng)
    line("general line", general(rng), general(rng), rng)
    line("slice 2", general(rng), wave(z, rng), rng)
    print("COMPLETE")


if __name__ == "__main__":
    main()
