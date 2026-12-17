import itertools

import numpy as np

from crossing import N, act, bianchi, grid, null, spaces


def values(c, plus):
    """rows: A, B, then q(x,y) = R(x,y,x,y) at sample points, for the basis plus of C_+"""
    r = plus.T.reshape(-1, N, N, N, N)
    rows, pts = [r[:, 0, 1, 0, 1], r[:, 2, 3, 2, 3]], []
    for a, b in itertools.product(np.arange(5) * np.pi / 5 + 0.1, np.arange(5) * np.pi / 5 + 0.2):
        x, y = np.array([np.cos(a), np.sin(a), 0, 0]), np.array([0, 0, np.cos(b), np.sin(b)])
        rows.append(np.einsum("nijkl,i,j,k,l->n", r, x, y, x, y))
        pts.append((x[0], x[1], y[2], y[3]))
    return np.array(rows), pts


def main():
    rng = np.random.default_rng(5)
    c, plus, minus = spaces(rng)
    kp = null(np.array([bianchi(np.kron(np.eye(N)[a], plus[:, i])) for a in range(N) for i in range(plus.shape[1])]).T)
    val, pts = values(c, plus)
    x0, x1, y0, y1 = np.array(pts).T
    for eps, big, m1, m2 in ((0.1, 100, 1.0, 0.3), (0.1, 1000, 1.0, 0.3), (0.05, 300, 1.0, -0.5), (0.0, 300, 1.0, 0.3), (0.1, 0, 1.0, 0.3), (0.1, -100, 1.0, 0.3)):
        dx = {0: -2 * eps * x0 * x1, 1: -x1 ** 2 - eps * x0 ** 2}
        dy = {0: -2 * eps * y0 * y1, 1: -y1 ** 2 - eps * y0 ** 2}
        yy, xx = (y0 ** 2 + y1 ** 2) / 2, (x0 ** 2 + x1 ** 2) / 2
        want = [np.r_[0, 0, dx[0] * yy + (x0 ** 2 - x1 ** 2) * (y0 ** 2 - y1 ** 2)],
                np.r_[big, 0, dx[1] * yy - 2 * x0 * x1 * (y0 ** 2 - y1 ** 2)],
                np.r_[0, 0, dy[0] * xx + 2 * x0 * x1 * 2 * y0 * y1],
                np.r_[0, big, dy[1] * xx + 2 * x0 * x1 * (y0 ** 2 - y1 ** 2)]]
        maps = np.concatenate([val @ kp.reshape(N, plus.shape[1], -1)[a] for a in range(N)])
        sol, _, rk, _ = np.linalg.lstsq(maps, np.concatenate(want), rcond=None)
        miss = np.abs(maps @ sol - np.concatenate(want)).max()
        s = (kp @ sol).reshape(N, plus.shape[1])
        q0 = np.r_[0.3, -0.7, m1 * (x0 ** 2 - x1 ** 2) * (y0 ** 2 - y1 ** 2) + m2 * 4 * x0 * x1 * y0 * y1]
        r = plus @ np.linalg.lstsq(val, q0, rcond=None)[0]
        rot = np.array([act(0, 1, r), act(2, 3, r)]) @ plus
        t = np.concatenate([rot, s])
        t = t / np.linalg.norm(t, axis=1)[:, None]
        out = []
        for m in (16, 40):
            lam = grid(m) @ plus
            size = np.prod(np.linalg.norm(lam, axis=2), axis=1)
            d = np.linalg.det(np.concatenate([lam, np.broadcast_to(t, (len(lam),) + t.shape)], axis=1)) / size
            out.append("grid %d: plus %d minus %d least %.2e" % (m, (d > 0).sum(), (d < 0).sum(), np.abs(d).min()))
        print("eps=%s L=%s m=(%s,%s) rank %d miss %.1e | %s" % (eps, big, m1, m2, rk, miss, " | ".join(out)), flush=True)


if __name__ == "__main__":
    main()
