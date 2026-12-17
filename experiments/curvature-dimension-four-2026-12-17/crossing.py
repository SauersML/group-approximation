import itertools
import sys

import numpy as np

N = 4
G = np.diag([-1.0, -1.0, 1.0, 1.0])
PAIRS = list(itertools.combinations(range(N), 2))


def wave(z, h):
    zz = np.outer(z, z)
    return (np.einsum("ik,jl->ijkl", zz, h) + np.einsum("jl,ik->ijkl", zz, h)
            - np.einsum("il,jk->ijkl", zz, h) - np.einsum("jk,il->ijkl", zz, h))


def null(m, tol=1e-9):
    u, s, v = np.linalg.svd(m)
    r = int((s > tol * s[0]).sum())
    return v[r:].T


def sym(x, y):
    return (np.outer(x, y) + np.outer(y, x)) / 2


def spaces(rng):
    full = []
    for _ in range(60):
        h = rng.normal(size=(N, N))
        full.append(wave(rng.normal(size=N), h + h.T).ravel())
    u, s, _ = np.linalg.svd(np.array(full).T, full_matrices=False)
    c = u[:, s > 1e-9 * s[0]]
    g = np.einsum("ai,bj,ck,dl->abcdijkl", G, G, G, G).reshape(256, 256)
    e, w = np.linalg.eigh((c.T @ g @ c + (c.T @ g @ c).T) / 2)
    return c, c @ w[:, e > 0], c @ w[:, e < 0]


def bianchi(s):
    s = s.reshape((N,) * 5)
    return (s + s.transpose(1, 2, 0, 3, 4) + s.transpose(2, 0, 1, 3, 4)).ravel()


def act(k, l, r):
    x = np.zeros((N, N))
    x[k, l], x[l, k] = 1, -1
    r = r.reshape((N,) * 4)
    return sum(np.moveaxis(np.tensordot(x, r, axes=(0, i)), 0, i) for i in range(4)).ravel()


def grid(m):
    out = []
    for i, j in itertools.product(range(m), repeat=2):
        for r in np.linspace(0.02, 0.98, m) * np.pi / 2:
            a, b = np.pi * i / m, np.pi * j / m
            p = np.cos(r) * np.array([np.cos(a), np.sin(a), 0, 0])
            q = np.sin(r) * np.array([0, 0, np.cos(b), np.sin(b)])
            pp = np.array([-p[1], p[0], 0, 0])
            qq = np.array([0, 0, -q[3], q[2]])
            n = (q @ q) * p - (p @ p) * q
            hs = [sym(pp, pp), sym(qq, qq), sym(pp, qq), sym(n, n), sym(n, pp), sym(n, qq)]
            out.append([wave(p + q, h).ravel() for h in hs])
    return np.array(out)


def main():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    c, plus, minus = spaces(rng)
    k1 = null(np.array([bianchi(np.kron(np.eye(N)[a], c[:, i])) for a in range(N) for i in range(c.shape[1])]).T)
    kp = null(np.array([bianchi(np.kron(np.eye(N)[a], plus[:, i])) for a in range(N) for i in range(plus.shape[1])]).T)
    print("dim C", c.shape[1], "C_+", plus.shape[1], "C_-", minus.shape[1], "K_1", k1.shape[1], "K_1 in C_+", kp.shape[1])
    lam = grid(16) @ plus
    size = np.prod(np.linalg.norm(lam, axis=2), axis=1)
    for kind, trials in (("any S", 300), ("S in C_+", 300)):
        good, least = 0, []
        for _ in range(trials):
            r = plus @ rng.normal(size=plus.shape[1])
            rot = np.array([act(0, 1, r), act(2, 3, r)]) @ plus
            if kind == "any S":
                s = (k1 @ rng.normal(size=k1.shape[1])).reshape(N, c.shape[1]) @ c.T @ plus
            else:
                s = (kp @ rng.normal(size=kp.shape[1])).reshape(N, plus.shape[1])
            t = np.linalg.qr(np.concatenate([rot, s]).T)[0].T
            m = np.concatenate([lam, np.broadcast_to(t, (len(lam),) + t.shape)], axis=1)
            d = np.linalg.det(m) / size
            f = min((d > 0).mean(), (d < 0).mean())
            least.append(f)
            good += f == 0
        print(kind, "one sign on the grid:", good, "of", trials, "median minority share", round(float(np.median(least)), 3))
    fixed = plus @ rng.normal(size=plus.shape[1])
    rot = np.array([act(0, 1, fixed), act(2, 3, fixed)]) @ plus
    counts = 0
    for _ in range(300):
        s = (kp @ rng.normal(size=kp.shape[1])).reshape(N, plus.shape[1])
        t = np.linalg.qr(np.concatenate([rot, s]).T)[0].T
        d = np.linalg.det(np.concatenate([lam, np.broadcast_to(t, (len(lam),) + t.shape)], axis=1))
        counts += (d > 0).all() or (d < 0).all()
    print("one fixed R, S in C_+: one sign", counts, "of 300")


if __name__ == "__main__":
    main()
