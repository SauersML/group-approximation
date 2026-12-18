"""Three Fleming-Viot particles on an interval, equal clocks: PROVED lower bounds for the two inequalities that give Sbar_3 > 0.

T_y = lifetime of a Brownian motion in (0,1) started at distance y from the nearer end; density f, distribution function F, I(s) = int_0^s F,
p = f_y / y, q = p at y = 0.   a(s) = b s + (2-b) (s-s0)^+,   g_y(s) = 2 s F_y(s) - (2-b) [I_y(s) - I_y((s-s0)^+)].
  (3)    int f_y f_z (g_y + g_z - a) ds >= 0                 for all y, z in (0,1/2]
  (INT)  mean over [0,1/2]^3 of phi > 9 c_0/4 = 4.5 n(1)     phi increasing, phi <= S_a = 2 sum over y of int f_x f_z g_y ds
Lemmas (proof page, section 7): f_z/q increases and q decreases in time; f, g and F(s')-F(s) have their minimum over a y-interval at an end;
p decreases in y; g and a increase in time; g_y + g_z - a >= 0 as soon as F_y and F_z are both >= 1/2.

Rigour.  b, s0 and all grid points are floating-point numbers, taken as exact.  Every value of exp, erfc, sin, sqrt and every closed formula is a ball of Arb
(python-flint) that contains the true value; tails of the series are added as balls.  Each ball is turned into a double on the safe side.
The long sums run in double arithmetic (IEEE, round to nearest); their rounding error is at most SAFE times the sum of the absolute values, see dot().
Run: python3 bounds_ball.py [delta h M processes]      default .01 .01 64 and all processors.   Needs python-flint and numpy.
"""
import math
import sys
import time
from multiprocessing import Pool, cpu_count
import numpy as np
from flint import arb, ctx

ctx.prec = 128
B, S0 = 1.125, 0.03125                                  # b and s0, exact binary fractions
b, s0, PI = arb(B), arb(S0), arb.pi()
SAFE = 1e-11                                            # n terms, each with fewer than 10 operations: error <= (n+10) 2^-52 < 1e-11 for n < 40000
CUT = 700                                               # exp(-CUT) stands for everything smaller


def low(x):
    """a double <= x (x a ball)"""
    return math.nextafter(float(x.lower()), -math.inf)


def upp(x):
    """a double >= x"""
    return math.nextafter(float(x.upper()), math.inf)


def pm(x):
    """the ball [-x, x], x >= 0"""
    return arb(0, x.upper())


def ex(x):
    """exp(-x), x >= 0"""
    return (-x).exp() if float(x) < CUT else pm((-arb(CUT - 1)).exp())


def J(u, s):
    """int_0^s erfc(u / sqrt(2 r)) dr for u > 0; between 0 and s erfc(u / sqrt(2 s))"""
    x = u * u / (2 * s)
    if float(x) > CUT:
        return pm(s * ex(x))
    return (s + u * u) * (u / (2 * s).sqrt()).erfc() - u * (2 * s / PI).sqrt() * ex(x)


def life(y, s):
    """balls for p, F, I at the exact doubles y >= 0, s > 0"""
    y0 = y == 0
    y, s = arb(y), arb(s)
    if float(s) < 0.3:                                  # images; from distance 8 on they are in the tail
        c = 1 / (2 * PI * s * s * s).sqrt()
        tail = 100 * (1 + 100 / s) * ex(32 / s)
        if y0:
            P = arb(1)
            for n in range(1, 8):
                P += (-2 if n % 2 else 2) * (1 - n * n / s) * ex(n * n / (2 * s))
            return c * (P + pm(tail)), arb(1), s
        P, F, I = pm(tail), pm(tail), pm(tail * s)
        for n in range(8):
            for u in (n + y, n + 1 - y):
                x = u * u / (2 * s)
                e = -1 if n % 2 else 1
                P += e * u * ex(x)
                F += e * ((u / (2 * s).sqrt()).erfc() if float(x) < CUT else pm(ex(x)))
                I += e * J(u, s)
        return c * P / y, F, I
    P, F, I = arb(0), arb(1), s - y * (1 - y)           # sines; the terms from k = 41 on are below exp(-2400)
    for k in range(1, 41, 2):
        m = k * PI
        e, z = ex(m * m * s / 2), (m * y).sin()
        P += 2 * m * m * e if y0 else 2 * m * z * e / y
        F -= 4 / m * z * e
        I += 8 / (m * m * m) * z * e
    t = pm(arb(-600).exp())
    return P + t, F + t, I + t


def a_of(s):
    """a at the exact double s"""
    return b * arb(s) + ((2 - b) * (arb(s) - s0) if s > S0 else 0)


def values(y, s):
    """p, F, g"""
    if y == 0:
        return life(y, s)[0], arb(1), a_of(s)
    p, F, I = life(y, s)
    if s > S0:
        d = s - S0                                      # exact: s0 = 2^-5 is a multiple of the last bit of s, and d < s
        assert arb(d) == arb(s) - s0
        I = I - life(y, d)[2]
    return p, F, 2 * arb(s) * F - (2 - b) * I


def row(job):
    """one y, all times: lower bounds of p(s) q(s')/q(s), F(s'), g(s); upper bounds of p(s') q(s)/q(s'), F(s)"""
    y, t, r = job
    ctx.prec = 128
    v = [values(y, s) for s in t]
    n = len(t) - 1
    pl = [max(0.0, low(v[j][0] * arb(r[j][0]))) for j in range(n)]
    pu = [upp(v[j + 1][0] * arb(r[j][1])) for j in range(n)]
    dF = [max(0.0, low(v[j + 1][1] - v[j][1])) for j in range(n)]
    g = [max(0.0, low(v[j][2])) for j in range(n)]
    return pl, pu, dF, g


def times(first, last, h):
    """exact doubles t_0 < t_1 < ..., and for each cell a lower bound of q(s')/q(s) and an upper bound of q(s)/q(s')"""
    n = math.ceil(math.log(last / first) / h) + 1
    t = [first * math.exp(j * h) for j in range(n + 1)]
    assert all(x < y for x, y in zip(t, t[1:])) and t[-1] >= last
    q = [life(0.0, s)[0] for s in t]
    return t, [(low(q[j + 1] / q[j]), upp(q[j] / q[j + 1])) for j in range(n)]


def table(pool, ys, t, r):
    R = pool.map(row, [(y, t, r) for y in ys], chunksize=1)
    return [np.array([x[i] for x in R]) for i in range(4)]


def dot(D, lo, up, size):
    """Lower bound of sum_j d_j * (number in [lo_j, up_j]) for each row, where D is the computed d and size >= |its summands| added.
    Rounding of D, a sign of D that comes out wrong, the products and the sum: each at most (n+10) 2^-53 sum(size * up)."""
    s = np.where(D > 0, D * lo, D * up).sum(-1)
    return s - SAFE * (size * up).sum(-1)


def inequality3(pool, delta, h):
    K, Y = math.ceil(math.log(100) / delta), math.ceil(math.log(2000) / delta)
    y = [0.5 * math.exp(-i * delta) for i in range(Y + 1)] + [0.0]            # y[0] = 1/2 exactly
    zs = y[K]
    t, r = times(zs * zs / 81, 1.5, h)
    assert life(0.5, t[-1])[1] > 0.5                                         # F_y >= F_(1/2) >= 1/2 from the last time on
    pl, pu, _, g = table(pool, y, t, r)
    n = len(t) - 1
    au = np.array([upp(a_of(s)) for s in t[1:]])
    wl = np.array([low(arb(t[j + 1]) - arb(t[j])) for j in range(n)])
    wu = np.array([upp(arb(t[j + 1]) - arb(t[j])) for j in range(n)])
    gm = np.minimum(g[:-1], g[1:])                                           # box i = [y[i+1], y[i]]
    worst, at, bad, boxes = 9.0, None, 0, 0
    for k in range(K):
        z0 = y[k + 1]
        j0 = max(j for j in range(n) if t[j] <= z0 * z0 / 80)
        zz = arb(z0) * arb(z0)
        lost = upp(4 * b / (PI * zz) * ex(zz / (2 * arb(t[j0]))))
        J_ = slice(j0, n)
        D = gm[k:Y + 1, J_] + gm[k, J_] - au[J_]
        size = gm[k:Y + 1, J_] + gm[k, J_] + au[J_]
        lo = pl[k:Y + 1, J_] * pl[k, J_] * wl[J_]
        up = pu[k + 1:Y + 2, J_] * pu[k + 1, J_] * wu[J_]
        s = dot(D, lo, up, size) - lost * (1 + SAFE)
        m = (au[J_] * up).sum(-1)
        boxes += len(s)
        bad += int((~(s > 1e-6 * m)).sum())
        i = int(np.argmin(s / m))
        if s[i] / m[i] < worst:
            worst, at = float(s[i] / m[i]), (y[k + i + 1], y[k + i], y[k + 1], y[k])
    print(f'(3) {boxes} boxes, {n} time cells: not proved {bad}; smallest bound / int a f f about {worst:.5f} at y in [{at[0]:.4f},{at[1]:.4f}], z in [{at[2]:.4f},{at[3]:.4f}]', flush=True)
    return bad == 0, zs


def corner(zs, delta, h):
    """y <= z <= zs: half-line, z = 1, y = c in [0,1], times tau = s/z^2 up to T = s0/zs^2.  All in balls.
    f/y and F, so also g, change by a relative eps.  As g_y + g_z <= 4s = (4/b) a, the integral changes by less than 13 eps int a f f; asked for: 100 eps."""
    z = arb(zs)
    T = s0 / (z * z)
    eps = 2 * (1 + (1 + z) ** 2 / s0) * ex((1 - 2 * z) / (2 * s0))            # relative error of f/y and F against the half-line, for all s <= s0
    end = low(T)
    n = math.ceil(math.log(80 * end) / h)
    v = [math.exp(j * h) / 80 for j in range(n)]
    v = [1 / 80] + [x for x in v[1:] if x < end] + [end]
    assert (1 / (2 * arb(end)).sqrt()).erfc() > 0.5 and life(zs, S0)[1] > 0.5  # the bracket is >= 0 later on, on the half-line and in the interval
    C = math.ceil(math.log(20) / delta)
    c = [1.0] + [math.exp(-i * delta) for i in range(1, C + 1)] + [0.0]
    tau = [arb(x) for x in v]
    G = lambda x, u: b * u if x == 0 else 2 * u * (arb(x) / (2 * u).sqrt()).erfc() - (2 - b) * J(arb(x), u)
    g = [[low(G(x, u)) for u in tau] for x in c]
    ok, worst = True, 9.0
    for i in range(C + 1):
        c1, c0 = arb(c[i]), arb(c[i + 1])
        s = -2 * b * ex(1 / (2 * tau[0]))
        m = arb(0)
        for j in range(len(tau) - 1):
            u, w = tau[j], tau[j + 1]
            D = arb(min(g[i][j], g[i + 1][j])) + arb(g[0][j]) - b * w
            lo = ex((1 + c1 * c1) / (2 * u)) / w ** 3 * (w - u)
            up = ex((1 + c0 * c0) / (2 * w)) / u ** 3 * (w - u)
            s += arb(low(D)) * (lo if low(D) > 0 else up)
            m += b * w * up
        ok = ok and bool(s > 100 * eps * m) and bool(s > 0)
        worst = min(worst, low(s / m))
    print(f'(3) corner: {C + 1} boxes, tau up to {end:.0f}, eps < {upp(eps):.1e}: proved {ok}; smallest bound / int a f f {worst:.5f}', flush=True)
    return ok


def integral(pool, M, h):
    t, r = times(1e-6, 1.5, h)
    y = [i / (2 * M) for i in range(M + 1)]                                  # exact if M is a power of 2
    assert math.log2(M) == int(math.log2(M))
    pl, _, dF, g = table(pool, y, t, r)
    f = pl * np.array(y)[:, None] * (1 - SAFE)
    A, Bz, G = (np.minimum(x[:-1], x[1:]) for x in (dF, f, g))
    S = np.zeros((M, M, M))                                                  # S[x,z,y]: lower bound of int f_x f_z g_y
    for x in range(M):
        S[x] = (A[x] * Bz) @ G.T
    # int f_x f_z g_y has two lower bounds, by exchanging the parts of x and z; take one, the same for equal triples
    S = np.maximum(S, S.transpose(1, 0, 2))
    T = 2 * (S + S.transpose(2, 1, 0) + S.transpose(0, 2, 1)) * (1 - SAFE)   # dying one y, x, z
    for ax in range(3):
        T = np.flip(np.minimum.accumulate(np.flip(T, ax), ax), ax)
    value = float(T.mean()) * (1 - SAFE)
    want = upp(arb(9) / 2 * (-arb(1) / 2).exp() / (2 * PI).sqrt())
    print(f'(INT) {M} cells per direction, {len(t) - 1} time cells: 8 int phi >= {value:.5f}, wanted > {want:.6f}: proved {value > want}', flush=True)
    return value > want


if __name__ == '__main__':
    a = sys.argv[1:]
    delta, h, M = float(a[0]) if a else .01, float(a[1]) if len(a) > 1 else .01, int(a[2]) if len(a) > 2 else 64
    start = time.time()
    with Pool(int(a[3]) if len(a) > 3 else cpu_count()) as pool:
        print(f'b = {B}, s0 = {S0}, delta = {delta}, h = {h}', flush=True)
        ok3, zs = inequality3(pool, delta, h)
        okc = corner(zs, delta, h)
        oki = integral(pool, M, h)
    print('BOTH INEQUALITIES PROVED: Sbar_3 > 0' if ok3 and okc and oki else 'NOT PROVED with these parameters', f'({time.time() - start:.0f} s)')
