import itertools
import sys
import time
from collections import Counter

import numpy as np

from flat_four_node import N, PAIRS, QUAD, SYM, basis, first, halves
from rank_large import centred

DUAL = (0, 1, 2, 3)


def reduce(x, p):
    return x - p * np.floor((x + 0.25) * np.float32(1.0 / p))


def rref(a, p):
    a = reduce(a.astype(np.float32), p)
    b, m, n = a.shape
    inv = np.array([0] + [pow(i, -1, p) for i in range(1, p)], dtype=np.float32)
    r, at = np.zeros(b, dtype=np.int64), np.arange(b)
    piv = np.zeros((b, n), dtype=bool)
    for c in range(n):
        ok = (a[:, :, c] != 0) & (np.arange(m)[None, :] >= r[:, None])
        has = ok.any(axis=1)
        s = at[has]
        if not len(s):
            continue
        i, j = ok[s].argmax(axis=1), r[s]
        top, old = a[s, i].copy(), a[s, j].copy()
        a[s, i] = old
        top = reduce(top * inv[top[:, c].astype(np.int64)][:, None], p)
        a[s, j] = top
        f = a[s, :, c].copy()
        f[np.arange(len(s)), j] = 0
        a[s] = reduce(a[s] - f[:, :, None] * top[:, None, :], p)
        piv[s, c] = True
        r[s] += 1
    return a, piv, r


def kernel(a, piv, p):
    b, _, n = a.shape
    k = int(piv[0].sum())
    pc = np.nonzero(piv)[1].reshape(b, k)
    fc = np.nonzero(~piv)[1].reshape(b, n - k)
    out = np.zeros((b, n, n - k), dtype=np.float32)
    t = np.arange(b)
    for q in range(n - k):
        out[t, fc[:, q], q] = 1
        out[t[:, None], pc, q] = reduce(-a[t[:, None], np.arange(k)[None, :], fc[:, q][:, None]], p)
    return out


def unit(x, y):
    def f(b, i, c, j):
        return int((min(b, i), max(b, i)) == x and (min(c, j), max(c, j)) == y)
    r = np.zeros((N,) * 4, dtype=np.int64)
    for b, c, i, j in itertools.product(range(N), repeat=4):
        r[b, c, i, j] = f(b, i, c, j) + f(c, j, b, i) - f(b, j, c, i) - f(c, i, b, j)
    return r


def wave(z, h):
    zz = np.outer(z, z)
    return (np.einsum("ik,jl->ijkl", zz, h) + np.einsum("jl,ik->ijkl", zz, h)
            - np.einsum("il,jk->ijkl", zz, h) - np.einsum("jk,il->ijkl", zz, h))


def points(p):
    for z in itertools.product(range(p), repeat=N):
        lead = [x for x in z if x]
        if lead and lead[0] == 1:
            yield np.array(z)


class Data:
    def __init__(self, p):
        self.p = p
        bas = basis(DUAL)
        self.units = np.array([unit(x, y) for x, y in itertools.product(SYM, SYM)])
        self.first = centred(np.array([first(u, bas) for u in self.units])).astype(np.float32)
        hv = centred(2 * halves(DUAL, bas) % 251).astype(np.int64) * pow(2, -1, p) % p
        self.sigma = hv[:, :, :, 300:].reshape(N, 24, 60).astype(np.float32)
        q = np.zeros((N, 24, 24, 24), dtype=np.float32)
        for i, (g, h) in enumerate(QUAD):
            q[:, :, g, h] = hv[:, :, :, i].reshape(N, 24)
        self.quad = q
        self.bas = bas
        self.waves = []
        for z in points(p):
            hs = []
            for i, j in SYM:
                h = np.zeros((N, N), dtype=np.int64)
                h[i, j] = h[j, i] = 1
                hs.append(wave(z, h).ravel() % p)
            self.waves.append(hs)
        self.waves = np.array(self.waves, dtype=np.float32)
        a, piv, r = rref(self.waves.reshape(1, -1, 256)[:, :400], p)
        assert r[0] == 20
        self.coord = np.nonzero(piv[0])[0]
        self.waves = self.waves[:, :, self.coord]
        assert (rref(self.waves, p)[2] == 6).all()

    def turned(self, r):
        out = []
        for x in self.bas.values():
            t = sum(np.moveaxis(np.tensordot(x, r, axes=(0, s)), 0, s) for s in range(4))
            out.append(t.ravel()[self.coord] % self.p)
        return np.array(out, dtype=np.float32)

    def kind(self, u):
        r = np.tensordot(u.astype(np.int64), self.units, axes=1) % self.p
        so = self.turned(r)
        k = int(rref(so[None], self.p)[2][0])
        both = np.concatenate([self.waves, np.broadcast_to(so, (len(self.waves),) + so.shape)], axis=1)
        meets = 6 + k - rref(both, self.p)[2]
        return 6 - k, int((meets > 0).sum()), int(meets.max())


def rank_one(y, v, p):
    m, t = np.zeros((1, v, v), dtype=np.float32), 0
    for a in range(v):
        for b in range(a, v):
            m[0, a, b] = m[0, b, a] = y[t]
            t += 1
    return int(rref(m, p)[2][0])


def study(d, us, count):
    p = d.p
    one = reduce(np.tensordot(us, d.first, axes=1), p)
    a, piv, r = rref(one, p)
    for k in np.unique(r):
        s = np.nonzero(r == k)[0]
        v = 24 - int(k)
        ker = kernel(a[s], piv[s], p)
        t = reduce(np.einsum("dxgh,bgi->bdxih", d.quad, ker, optimize=True), p)
        t = reduce(np.einsum("bdxih,bhj->bdxij", t, ker, optimize=True), p)
        cols = [t[..., i, j] + (t[..., j, i] if i != j else 0) for i in range(v) for j in range(i, v)]
        inner = np.concatenate([np.broadcast_to(d.sigma, (len(s),) + d.sigma.shape), reduce(np.stack(cols, axis=-1), p)], axis=-1)
        m = reduce(np.einsum("bex,bdxc->bdec", one[s], inner, optimize=True), p).reshape(len(s), 96, -1)
        b, piv2, r2 = rref(m, p)
        lost = 60 - piv2[:, :60].sum(axis=1)
        dy = len(cols) - piv2[:, 60:].sum(axis=1)
        count["dim V=%d" % v] += len(s)
        count["sigma kernel=0"] += int((lost == 0).sum())
        count["quadratic kernel=0"] += int((dy == 0).sum())
        for i in np.nonzero(dy > 0)[0]:
            ra = -1
            if dy[i] == 1:
                w = kernel(b[i:i + 1], piv2[i:i + 1], p)[0]
                w = w[60:][:, np.abs(w[60:]).sum(axis=0) > 0]
                ra = rank_one(w[:, -1], v, p)
            stab, meet, most = d.kind(us[s[i]])
            count["BAD V=%d sigma=%d quad=%d rank=%d stabilizer=%d waves=%d,%d" % (v, lost[i], dy[i], ra, stab, meet, most)] += 1
            count["BAD all"] += 1


def main():
    seconds, seed = float(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(seed)
    for p in (5, 7, 11):
        d, count, n, start = Data(p), Counter(), 0, time.time()
        while time.time() - start < seconds:
            study(d, rng.integers(0, p, size=(500, 100)).astype(np.float32), count)
            n += 500
        print("p=%d seed=%d samples=%d" % (p, seed, n), "p^-3,-4,-5 times samples:", [round(n / p ** e, 1) for e in (3, 4, 5)])
        for key, c in sorted(count.items(), key=lambda x: -x[1])[:60]:
            print("  p=%d %8d %s" % (p, c, key))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
