import itertools
import sys

import numpy as np

N = 4
SYM = list(itertools.combinations_with_replacement(range(N), 2))
PAIRS = list(itertools.combinations(range(N), 2))
MONO = [m for d in (2, 3, 4, 5) for m in itertools.combinations_with_replacement(range(N), d)]


def curv_of_hessian(d2):
    """d2[a,b,i,j] = d_a d_b h_ij; linear curvature R_ijkl"""
    return (np.einsum("jkil->ijkl", d2) + np.einsum("iljk->ijkl", d2)
            - np.einsum("ikjl->ijkl", d2) - np.einsum("jlik->ijkl", d2)) / 2


def second(m):
    """list of (a, b, coefficient, rest) with d_a d_b x^m = sum coefficient * x^rest"""
    out = []
    for p, q in itertools.permutations(range(len(m)), 2):
        rest = tuple(m[r] for r in range(len(m)) if r not in (p, q))
        out.append((m[p], m[q], rest))
    return out


SEC = {m: second(m) for m in MONO}


def field(coef):
    """polynomial curvature field: dictionary rest -> tensor"""
    acc = {}
    for m, h in coef.items():
        for a, b, rest in SEC[m]:
            t = acc.setdefault(tuple(sorted(rest)), np.zeros((N,) * 4))
            t[a, b] += h
    return {r: curv_of_hessian(t) for r, t in acc.items()}


def value(f, x):
    return sum(np.prod([x[i] for i in r]) * t if r else t for r, t in f.items())


def rotation(th):
    a = np.zeros((N, N))
    for c, (i, j) in zip(th, PAIRS):
        a[i, j], a[j, i] = c, -c
    e, t = np.eye(N), np.eye(N)
    for k in range(1, 14):
        t = t @ a / k
        e = e + t
    return e


def rotate(g, r):
    return np.einsum("ai,bj,ck,dl,ijkl->abcd", g, g, g, g, r, optimize=True)


def wave(z, h):
    zz = np.outer(z, z)
    return (np.einsum("ik,jl->ijkl", zz, h) + np.einsum("jl,ik->ijkl", zz, h)
            - np.einsum("il,jk->ijkl", zz, h) - np.einsum("jk,il->ijkl", zz, h))


def sym(i, j):
    h = np.zeros((N, N))
    h[i, j] = h[j, i] = 1
    return h


def bianchi(z, u):
    s = np.einsum("a,bcij->abcij", z, u)
    s = s + s.transpose(1, 2, 0, 3, 4) + s.transpose(2, 0, 1, 3, 4)
    return np.array([s[t + p] for t in itertools.combinations(range(N), 3) for p in PAIRS])


def sample(rng):
    """field whose tangent space at 0 meets Lambda_e1; returns field and the direction tau in R^10"""
    coef = {}
    for m in MONO:
        h = rng.normal(size=(N, N))
        coef[m] = (h + h.T) / 2
    f = field(coef)
    v, th = rng.normal(size=N), rng.normal(size=6)
    e1 = np.eye(N)[0]
    lam = wave(e1, sum(rng.normal() * sym(i, j) for i, j in SYM if i > 0))
    eps = 1e-5
    turn = (rotate(rotation(eps * th), f[()]) - rotate(rotation(-eps * th), f[()])) / (2 * eps)
    want = lam - turn - sum(v[i] * f[(i,)] for i in range(N))
    cubic = [m for m in MONO if len(m) == 3]
    cols = []
    for m in cubic:
        for i, j in SYM:
            g = field({m: sym(i, j)})
            cols.append(sum(v[a] * g.get((a,), 0) for a in range(N)).ravel())
    sol = np.linalg.lstsq(np.array(cols).T, want.ravel(), rcond=None)[0]
    k = 0
    for m in cubic:
        for i, j in SYM:
            coef[m] = coef[m] + sol[k] * sym(i, j)
            k += 1
    return field(coef), np.r_[v, th]


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    for seed in range(trials):
        rng = np.random.default_rng(100 + seed)
        f, tau = sample(rng)
        tau = tau / np.linalg.norm(tau)
        cross = np.linalg.svd(tau[None])[2][1:]
        far = [wave(np.eye(N)[0], sym(i, j)) for i, j in SYM]

        def u(y):
            return rotate(rotation(y[4:]), value(f, y[:4]))

        def both(q):
            y, z, t = q[:10], np.r_[1, q[10:13]], tau + q[13:22] @ cross
            d = 1e-3
            du = (8 * (u(y + d * t) - u(y - d * t)) - (u(y + 2 * d * t) - u(y - 2 * d * t))) / (12 * d)
            return np.r_[q[10:13], bianchi(z, u(y)), bianchi(z, du)]
        n, d = 22, 2e-3
        base, eye = both(np.zeros(n)), np.eye(n) * d
        plus, minus = np.array([both(e) for e in eye]), np.array([both(-e) for e in eye])
        jac = ((plus - minus) / (2 * d)).T
        hes = np.zeros((len(base), n, n))
        for i in range(n):
            hes[:, i, i] = (plus[i] + minus[i] - 2 * base) / d ** 2
            for j in range(i):
                hes[:, i, j] = hes[:, j, i] = (both(eye[i] + eye[j]) - both(eye[i] - eye[j]) - both(eye[j] - eye[i]) + both(-eye[i] - eye[j])) / (4 * d * d)
        k = 3 + 24
        sg = np.linalg.svd(jac[k:])
        rank_g = int((sg[1] > 1e-4 * sg[1][0]).sum())
        tan = sg[2][rank_g:].T
        left = np.linalg.svd(np.concatenate([jac[:k], jac[k:]]))
        rk = int((left[1] > 1e-4 * left[1][0]).sum())
        nul = left[0][:, rk:].T
        qs = np.array([tan.T @ np.einsum("a,aij->ij", e, hes) @ tan for e in nul])
        uu, s, vv = np.linalg.svd(qs.reshape(len(qs), -1), full_matrices=False)
        dim = int((s > 1e-3 * s[0]).sum())
        qs = vv[:dim].reshape(dim, tan.shape[1], -1)
        m = tan.shape[1]
        best = np.inf
        for start in range(4):
            b = np.random.default_rng(start).normal(size=(m, m))
            step, last = 0.1, np.inf
            for it in range(20000):
                rho = b @ b.T
                tr = np.trace(rho)
                rho = rho / tr
                val = np.einsum("aij,ij->a", qs, rho)
                obj = val @ val
                if obj > last:
                    b, step = keep, step / 2
                    last = np.inf
                    if step < 1e-9:
                        break
                    continue
                keep, last = b, obj
                g = np.einsum("a,aij->ij", val, qs)
                g = g - np.sum(g * rho) * np.eye(m)
                b = b - step * 4 * g @ b / tr
                step *= 1.05
                if obj < 1e-20:
                    break
            rho = keep @ keep.T / np.trace(keep @ keep.T)
            val = np.einsum("aij,ij->a", qs, rho)
            low = np.linalg.eigvalsh(np.einsum("a,aij->ij", val, qs))[0] / max(np.linalg.norm(val), 1e-300)
            best = min(best, np.linalg.norm(val))
        print("seed %d |G(0)| %.1e rank G %d tangent %d singular gap %.1e/%.1e left null %d forms %d min|tr(rho Q)| %.2e certificate lambda_min %.2e rank rho %d"
              % (seed, np.abs(base[k:]).max(), rank_g, m, sg[1][rank_g - 1], sg[1][rank_g] if rank_g < len(sg[1]) else 0, len(nul), dim, best, low, (np.linalg.eigvalsh(rho) > 1e-6).sum()), flush=True)


if __name__ == "__main__":
    main()
