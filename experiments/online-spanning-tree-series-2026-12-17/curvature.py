"""Curvature of the metric behind the online spanning tree.

G = H(x, grad G), H(x,b) = 1/2 <b, A(x) b>, so G = 1/2 dist(0,x)^2 for the metric g = A(x)^-1 on the states x.
Cut-off K: pieces with more than K places count as joined (b_m = 0 for m > K).
H = 1/2 sum i x_i b_i^2 + 1/4 sum ij x_i x_j (2 b_i b_j + b_k^2 - 2 (b_i+b_j) b_k),  k = i+j.
If all sectional curvatures are <= 0 there are no conjugate points, so no kinks of G.
Prints the largest sectional curvature found, the largest eigenvalue of the curvature operator, and the largest
curvature of planes that contain the velocity A b with i b_i decreasing in [0,2] (only these matter for G).
"""
import sys
from itertools import combinations

import numpy as np

rng = np.random.default_rng(3)


def coefficients(K):
    """A(x) = sum_a x_a P[a] + sum_ab x_a x_b S[a,b]"""
    P = np.zeros((K, K, K))
    S = np.zeros((K, K, K, K))
    for i in range(1, K + 1):
        P[i - 1, i - 1, i - 1] = i
        for j in range(1, K + 1):
            w = 0.25 * i * j
            M = np.zeros((K, K))
            M[i - 1, j - 1] += 2
            k = i + j
            if k <= K:
                M[k - 1, k - 1] += 1
                M[i - 1, k - 1] -= 2
                M[j - 1, k - 1] -= 2
            S[i - 1, j - 1] += w * (M + M.T)
    return P, S


def riemann(A, dA, ddA):
    """R_abcd with R_abab > 0 on a sphere, in an orthonormal frame; also the frame."""
    g = np.linalg.inv(A)
    dg = -np.einsum("ij,ajk,kl->ail", g, dA, g)
    t = np.einsum("ij,ajk,kl,blm,mn->abin", g, dA, g, dA, g)
    ddg = t + t.transpose(1, 0, 2, 3) - np.einsum("ij,abjk,kl->abil", g, ddA, g)
    low = 0.5 * (np.einsum("bca->abc", dg) + np.einsum("cba->abc", dg) - dg)      # Gamma_{a,bc}
    up = np.einsum("ea,abc->ebc", A, low)
    R = 0.5 * (np.einsum("bcad->abcd", ddg) + np.einsum("adbc->abcd", ddg)
               - np.einsum("acbd->abcd", ddg) - np.einsum("bdac->abcd", ddg))
    R += np.einsum("ebc,ead->abcd", low, up) - np.einsum("ebd,eac->abcd", low, up)
    F = np.linalg.cholesky(A)                     # columns are orthonormal vectors: F^T g F = 1
    R = np.einsum("abcd,ai,bj,ck,dl->ijkl", R, F, F, F, F)
    return R, F


def top_plane(R, starts=8, steps=40, u0=None):
    n = R.shape[0]
    best = -np.inf
    for _ in range(1 if u0 is not None else starts):
        u = rng.normal(size=n) if u0 is None else u0.copy()
        u /= np.linalg.norm(u)
        for _ in range(1 if u0 is not None else steps):
            M = np.einsum("abcd,a,c->bd", R, u, u)
            Q = np.linalg.svd(u.reshape(1, -1))[2][1:].T
            w, V = np.linalg.eigh(Q.T @ ((M + M.T) / 2) @ Q)
            best = max(best, w[-1])
            u = Q @ V[:, -1]
    return best


def check():
    """hyperbolic plane A = y^2 1 has curvature -1; sphere A = (1+r^2)^2/4 1 has +1"""
    for name, f in (("hyperbolic", lambda p: p[1] ** 2 * np.eye(3)),
                    ("sphere", lambda p: (1 + p @ p) ** 2 / 4 * np.eye(3))):
        p, e = np.array([0.3, 0.7, 0.2]), 1e-3
        I = np.eye(3) * e
        d = np.array([(f(p + a) - f(p - a)) / (2 * e) for a in I])
        dd = np.array([[(f(p + a + b) - f(p + a - b) - f(p - a + b) + f(p - a - b)) / (4 * e * e) for b in I] for a in I])
        R, _ = riemann(f(p), d, dd)
        print("self-test", name, round(top_plane(R), 4))


def main():
    check()
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    for K in (2, 3, 4, 5, 6, 8):
        P, S = coefficients(K)
        ddA = S + S.transpose(1, 0, 2, 3)
        res = {"plane": (-np.inf, None), "operator": (-np.inf, None), "radial": (-np.inf, None)}
        count = {k: 0 for k in res}
        pairs = list(combinations(range(K), 2))
        for t in range(N if K < 8 else N // 4):
            y = rng.dirichlet(np.ones(K)) if t % 2 else 10 ** rng.uniform(-3, 0, K)
            y *= (rng.uniform() if t % 3 else 0.999) / y.sum()
            x = y / np.arange(1, K + 1)
            dA = P + np.einsum("abij,b->aij", ddA, x)
            A = np.einsum("aij,a->ij", P, x) + np.einsum("abij,a,b->ij", S, x, x)
            R, F = riemann(A, dA, ddA)
            v = {"plane": top_plane(R)}
            O = np.array([[R[a, b, c, d] for c, d in pairs] for a, b in pairs])
            v["operator"] = np.linalg.eigvalsh((O + O.T) / 2)[-1]
            B = np.sort(rng.uniform(0, 2, K))[::-1] if t % 2 else 2 - np.cumsum(rng.dirichlet(np.ones(K + 1)))[:K] * rng.uniform(0, 2)
            b = B / np.arange(1, K + 1)
            v["radial"] = top_plane(R, u0=np.linalg.solve(F, A @ b))
            for k in res:
                scale = 1e-9 * (1 + abs(R).max())
                if v[k] > scale:
                    count[k] += 1
                if v[k] > res[k][0]:
                    res[k] = (v[k], np.round(y, 4).tolist())
        print("K", K, "points", N if K < 8 else N // 4)
        for k in res:
            print("   ", k, "max %.5g" % res[k][0], "positive at", count[k], "points; y =", res[k][1], flush=True)


main()
