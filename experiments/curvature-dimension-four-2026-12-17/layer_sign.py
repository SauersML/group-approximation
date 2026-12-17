import sys

import numpy as np

from layer_hull import bianchi, rotate, rotation, sample, value


def cone(qs, v, rounds=6000):
    """least |tr(P Q)/2 - v| over P >= 0, accelerated projected gradient"""
    a = qs.reshape(len(qs), -1) / 2
    lip = np.linalg.svd(a, compute_uv=False)[0] ** 2
    m = qs.shape[1]
    p = z = np.zeros((m, m))
    t, last = 1.0, np.inf
    for _ in range(rounds):
        r = a @ z.ravel() - v
        g = (a.T @ r).reshape(m, m)
        w, e = np.linalg.eigh(z - g / lip)
        new = (e * np.maximum(w, 0)) @ e.T
        now = np.linalg.norm(a @ new.ravel() - v)
        if now > last:
            t, z = 1.0, p
            last = np.inf
            continue
        tn = (1 + np.sqrt(1 + 4 * t * t)) / 2
        z = new + (t - 1) / tn * (new - p)
        p, t, last = new, tn, now
        if now < 1e-9 * np.linalg.norm(v):
            break
    return p, a @ p.ravel() - v


def study(seed):
    rng = np.random.default_rng(100 + seed)
    f, tau = sample(rng)
    tau = tau / np.linalg.norm(tau)
    cross = np.linalg.svd(tau[None])[2][1:]
    e1 = np.eye(4)[0]

    def u(y):
        return rotate(rotation(y[4:]), value(f, y[:4]))

    def both(q):
        y, z, t = q[:10], np.r_[1, q[10:13]], tau + q[13:22] @ cross
        d = 1e-3
        du = (8 * (u(y + d * t) - u(y - d * t)) - (u(y + 2 * d * t) - u(y - 2 * d * t))) / (12 * d)
        return np.r_[q[10:13], bianchi(z, u(y)), bianchi(z, du)]
    n, d, k = 22, 2e-3, 27
    base, eye = both(np.zeros(n)), np.eye(n) * d
    plus, minus = np.array([both(e) for e in eye]), np.array([both(-e) for e in eye])
    jac = ((plus - minus) / (2 * d)).T
    hes = np.zeros((len(base), n, n))
    for i in range(n):
        hes[:, i, i] = (plus[i] + minus[i] - 2 * base) / d ** 2
        for j in range(i):
            hes[:, i, j] = hes[:, j, i] = (both(eye[i] + eye[j]) - both(eye[i] - eye[j]) - both(eye[j] - eye[i]) + both(-eye[i] - eye[j])) / (4 * d * d)
    tan = np.linalg.svd(jac[k:])[2][14:].T
    nul = np.linalg.svd(jac)[0][:, 22:].T
    h = 1e-2
    c = [u(i * h * tau) for i in range(-3, 4)]
    two = (2 * c[0] - 27 * c[1] + 270 * c[2] - 490 * c[3] + 270 * c[4] - 27 * c[5] + 2 * c[6]) / (180 * h ** 2)
    three = (c[0] - 8 * c[1] + 13 * c[2] - 13 * c[4] + 8 * c[5] - c[6]) / (8 * h ** 3)
    vec = np.r_[np.zeros(3), bianchi(e1, two) / 2, bianchi(e1, three) / 6]
    v = nul @ vec
    qs = np.array([tan.T @ np.einsum("a,aij->ij", e, hes) @ tan for e in nul])
    uu, s, vv = np.linalg.svd(qs.reshape(len(qs), -1), full_matrices=True)
    dim = int((s > 1e-3 * s[0]).sum())
    rest = np.linalg.norm(uu.T[dim:] @ v) / np.linalg.norm(v)
    q = vv[:dim].reshape(dim, 8, 8)
    w = (uu.T[:dim] @ v) / s[:dim]
    q = (q + q.transpose(0, 2, 1)) / 2
    p, r = cone(q, w)
    miss = np.linalg.norm(r) / np.linalg.norm(w)
    low = np.linalg.eigvalsh(np.einsum("a,aij->ij", r / max(np.linalg.norm(r), 1e-300), q))[0]
    p2, r2 = cone(q, -w)
    return dim, len(nul), rest, miss, low, (np.linalg.eigvalsh(p) > 1e-6 * max(np.trace(p), 1e-300)).sum(), np.linalg.norm(r2) / np.linalg.norm(w)


def main():
    first, last = int(sys.argv[1]), int(sys.argv[2])
    barrier = allowed = other = 0
    for seed in range(first, last):
        dim, nn, rest, miss, low, rk, opposite = study(seed)
        if miss < 1e-6:
            kind, allowed = "ALLOWED", allowed + 1
        elif low > -1e-3 * 1 and miss > 1e-3:
            kind, barrier = "BARRIER", barrier + 1
        else:
            kind, other = "unclear", other + 1
        print("seed %d forms %d null %d check(Q=0 gives V=0) %.1e miss %.2e lambda_min(certificate) %.1e rank P %d | opposite sign miss %.2e | %s"
              % (seed, dim, nn, rest, miss, low, rk, opposite, kind), flush=True)
    print("barrier %d allowed %d unclear %d" % (barrier, allowed, other))


if __name__ == "__main__":
    main()
