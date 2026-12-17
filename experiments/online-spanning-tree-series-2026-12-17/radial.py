"""Curvature of the planes that contain the velocity, for the metric behind the online spanning tree.

H(x,b) = 1/2 <b, A(x) b>, G = H(x, grad G), so G = 1/2 dist(0,x)^2 for the metric A^-1.
Conjugate points need a plane containing the velocity A b with positive curvature.
Along x' = H_b, b' = -H_x put N = H_bx, S = H_xx, W = A^-1, D = W' + N^T W + W N. Then the curvature form is
    R = S - 1/2 (D' + N^T D + D N) + 1/4 D A D        (quadratic form on vectors dx).
Here: its largest eigenvalue orthogonal to the velocity, h = (largest sectional curvature) * |velocity|^2.
If b = grad G then |velocity|^2 = 2 G. On the path to x the Jacobi equation is J'' = -R J with t^2 R <= max h, so by
Hardy's inequality  int |J'|^2 >= int |J|^2 / (4 t^2)  there is no conjugate point as long as h <= 1/4.
Part 1: self-tests (hyperbolic plane -1, sphere +1).
Part 2: random states, B_k = k b_k decreasing with  -dlog B/dlog k <= gamma.
Part 3: states and b on true characteristics, started near x = 0 and followed to total mass 1.
Cut-off K: pieces with more than K places count as joined (b_m = 0 for m > K).
"""
import sys

import numpy as np

rng = np.random.default_rng(5)


def model(K):
    P = np.zeros((K, K, K))
    S = np.zeros((K, K, K, K))
    for i in range(1, K + 1):
        P[i - 1, i - 1, i - 1] = i
        for j in range(1, K + 1):
            M = np.zeros((K, K))
            M[i - 1, j - 1] += 2
            k = i + j
            if k <= K:
                M[k - 1, k - 1] += 1
                M[i - 1, k - 1] -= 2
                M[j - 1, k - 1] -= 2
            S[i - 1, j - 1] += 0.25 * i * j * (M + M.T)
    return np.zeros((K, K)), P, 2 * S


def largest(mod, x, b):
    C, P, T = mod
    Tx = np.tensordot(T, x, (1, 0))                      # [a,i,j]
    dA = P + Tx                                          # dA/dx_a
    A = C + np.tensordot(x, P, 1) + 0.5 * np.tensordot(x, Tx, 1)
    A = (A + A.T) / 2
    Tb = T @ b                                           # [a,c,i]
    N = (dA @ b).T
    S = 0.5 * (Tb @ b)
    v = A @ b
    db = -0.5 * ((dA @ b) @ b)
    acc = N @ v + A @ db
    A1 = np.tensordot(v, dA, 1)
    A2 = np.tensordot(acc, dA, 1) + np.tensordot(v, np.tensordot(T, v, (1, 0)), 1)
    N1 = (dA @ db).T + np.tensordot(v, Tb, 1).T
    W = np.linalg.inv(A)
    W1 = -W @ A1 @ W
    W2 = 2 * W @ A1 @ W @ A1 @ W - W @ A2 @ W
    D = W1 + N.T @ W + W @ N
    D1 = W2 + N1.T @ W + N.T @ W1 + W1 @ N + W @ N1
    R = S - 0.5 * (D1 + N.T @ D + D @ N) + 0.25 * D @ A @ D
    F = np.linalg.cholesky(A)
    R = F.T @ R @ F
    u = F.T @ b
    Q = np.linalg.svd(u.reshape(1, -1))[2][1:].T
    R = Q.T @ ((R + R.T) / 2) @ Q
    w = np.linalg.eigvalsh(R)
    return w[-1], 1e-10 * (1 + abs(w).max())


def selftest():
    n = 3
    I = np.eye(n)
    T = np.zeros((n,) * 4)
    T[n - 1, n - 1] = 2 * I
    x, b = np.array([0.3, 0.2, 0.7]), np.array([0.4, -1.1, 0.6])
    print("hyperbolic, expected -1:", largest((np.zeros((n, n)), np.zeros((n,) * 3), T), x, b)[0] / (x[2] ** 2 * b @ b))
    T = np.zeros((n,) * 4)
    for a in range(n):
        for c in range(n):
            T[a, c, a, c] -= 1
            T[a, c, c, a] -= 1
    print("sphere, expected 1:", largest((I, np.zeros((n,) * 3), T), x, b)[0] / (b @ b - (b @ x) ** 2), flush=True)


def state(K):
    y = np.full(K, 1e-5)
    m = rng.integers(1, min(K, 6) + 1)
    y[rng.choice(K, m, replace=False)] += rng.dirichlet(np.full(m, 0.7))
    return y / y.sum() * (0.999 if rng.uniform() < 0.5 else rng.uniform(0.01, 1))


def random_states(K, mod, gamma, n):
    k = np.arange(1, K + 1)
    best, count, over = (-np.inf,), 0, 0
    for _ in range(n):
        y = state(K)
        slope = np.zeros(K)
        lo, on = 1, rng.uniform() < 0.5
        while lo < K:                                    # slopes switch between 0 and gamma
            hi = min(K, lo + 1 + int(rng.exponential(K / 4)))
            slope[lo:hi] = gamma if on else 0
            lo, on = hi, not on
        B = rng.uniform(0.2, 2) * np.exp(-np.cumsum(slope * np.log(k / np.maximum(k - 1, 1))))
        w, tol = largest(mod, y / k, B / k)
        count += w > tol
        over += w > 0.25
        if w > best[0]:
            best = (w, y, B)
    print("K %d slope <= %g: largest h %.5g, positive %d, above 1/4 %d, of %d" % (K, gamma, best[0], count, over, n))
    if best[0] > 0:
        big = np.nonzero(best[1] > 1e-3)[0]
        print("    y", {int(i + 1): round(float(best[1][i]), 4) for i in big}, "B", np.round(best[2], 3).tolist(), flush=True)


def characteristics(K, mod, n):
    C, P, T = mod
    k = np.arange(1, K + 1)
    s = k[:, None] + k[None, :]
    c2 = np.where(s <= K, np.outer(k, k) / s ** 2 / 3, 2 / 3)

    def flow(x, b):
        dA = P + np.tensordot(T, x, (1, 0))
        A = np.tensordot(x, P, 1) + 0.5 * np.tensordot(x, dA - P, 1)
        return A @ b, b - 0.5 * ((dA @ b) @ b)

    best, count, states, slope, low = (-np.inf,), 0, 0, 0.0, 2.0
    for _ in range(n):
        y = state(K)
        x = 1e-4 * y / y.sum() / k
        b = 2 / k - 2 * c2 @ x
        h, step = 0.02, 0
        while (k * x).sum() < 1 and step < 1500:
            if step % 10 == 0 and (k * x).sum() > 0.01:
                w, tol = largest(mod, x, b)
                states += 1
                count += w > tol
                if w > best[0]:
                    best = (w, k * x, k * b)
                B = k * b
                slope = max(slope, float(np.max(-np.diff(np.log(B)) / np.diff(np.log(k)))))
                low = min(low, float(B.min()))
            k1 = flow(x, b)
            k2 = flow(x + h / 2 * k1[0], b + h / 2 * k1[1])
            k3 = flow(x + h / 2 * k2[0], b + h / 2 * k2[1])
            k4 = flow(x + h * k3[0], b + h * k3[1])
            x = x + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
            b = b + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
            step += 1
    print("K %d characteristics: largest h %.5g (1/4 allowed), positive %d of %d states; steepest slope of B %.4g, smallest B %.4g"
          % (K, best[0], count, states, slope, low))
    big = np.nonzero(best[1] > 1e-2)[0]
    print("    y", {int(i + 1): round(float(best[1][i]), 4) for i in big}, "B", np.round(best[2], 3).tolist(), flush=True)


def main():
    selftest()
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    for K in (4, 8, 12, 20, 32):
        mod = model(K)
        m = n if K <= 12 else n // 4
        for gamma in (0.5, 1, 2, 50):
            random_states(K, mod, gamma, m)
        characteristics(K, mod, max(3, m // 40))


main()
