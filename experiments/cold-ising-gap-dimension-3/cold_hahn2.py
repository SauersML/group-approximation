# memory: under 1 GB; time: "quick" about 10 minutes, "long" about 60 minutes (estimates); one core; packages: numpy, scipy
# Lozenge tilings of a hexagon with sides a, b, c; M = a+b+c.  On the line number k (diagonal j-i = k of the a x b floor)
# the n = min(a, b, b-k, a+k) horizontal lozenges sit at places 0..N, N = c+n-1, with weight  prod (x_i-x_j)^2 prod w(x_i),
# w(x) = (x+1)...(x+al) (N+1-x)...(N+be-x),  al = |b-a-k|, be = |k|.   phi_j = orthonormal functions = eigenvectors of
# d(x) phi(x) - e(x) phi(x+1) - e(x-1) phi(x-1) = j(j+al+be+1) phi(x).      Printed, as a function of M:
#   F    max of M^(1/2) |phi_n|, M^(1/2) |phi_(n-1)| over the places in the bulk
#        bulk = inside the inscribed ellipse shrunk by the factor 1-room about its centre, so at a distance of at least c M from it
#   kap  kappa_n / M in the formula of Christoffel and Darboux
#   H    max of |x-y| |K(x,y)|, both in the bulk
#   V    max of Var N_I / log(1+|I|), I in the bulk, |I| >= 2;     Vw = largest Var N_I with |I| <= 2 M^(1/2)
#   E    max of M |K(x,x) - rho(x)| in the bulk, rho = arccos(v/2u)/pi
# Ellipse: with p = c, q = b, r = a, s = a+k:  P(x,s) = v^2 - 4u^2 = (u1+u2-lam)^2 - 4 u1 u2,  u1 = (x+q-s)(p+s-x),
# u2 = x(p+r-x), lam = s(q+r-s), is a polynomial of degree two and touches all six sides; both are checked with whole numbers.
# Controls that have to be caught: a weight with al+1; the exponent 0.6 instead of 0.5; all places instead of the bulk;
# a density that is off by M^(-0.8); the region |v| <= 1.8 u on every line, which contains the points where the ellipse touches a side.
import sys, time
from math import sqrt, log, pi
import numpy as np
from scipy.linalg import eigh_tridiagonal

T0 = time.time()
ROOMS = (0.1, 0.3)
FAULTS = []


def say(*w):
    print(*w, flush=True)


def params(a, b, c, k):
    n = min(a, b, b - k, a + k)
    return n, c + n - 1, abs(b - a - k), abs(k)


def matrix(N, al, be):
    x = np.arange(N + 1, dtype=float)
    d = (x + al + 1) * (N - x) + x * (N + be + 1 - x)
    y = x[:-1]
    e = np.sqrt((y + al + 1) * (N - y) * (y + 1) * (N + be - y))
    return d, e


def functions(n, N, al, be, low):
    d, e = matrix(N, al, be)
    w, v = eigh_tridiagonal(d, -e, select='i', select_range=(low, n))
    j = np.arange(low, n + 1, dtype=float)
    err = np.max(np.abs(w - j * (j + al + be + 1))) / (1 + np.max(d))
    return d, e, v, err


def kappa(n, N, al, be):
    m = n - 1
    s = al + be
    A = (m + s + 1) * (m + al + 1) * (N - m) / ((2 * m + s + 1) * (2 * m + s + 2))
    C = n * (n + s + N + 1) * (n + be) / ((2 * n + s) * (2 * n + s + 1))
    return sqrt(A * C)


# ---------- 1. the ensemble against plain counting ----------

def floors(a, b, c):
    rows = []

    def row(prefix, top):
        if len(prefix) == b:
            rows.append(tuple(prefix))
            return
        for h in range(top + 1):
            row(prefix + [h], h)
    row([], c)
    out = []

    def down(done):
        if len(done) == a:
            out.append(tuple(done))
            return
        for r in rows:
            if not done or all(r[j] <= done[-1][j] for j in range(b)):
                down(done + [r])
    down([])
    return out


def counting():
    say('== 1. ensemble against a list of all tilings: largest difference of one- and two-place chances')
    worst, wrong, seen = 0.0, [], 0
    for a, b, c in ((1, 1, 1), (1, 2, 2), (2, 2, 2), (2, 3, 2), (3, 2, 2), (2, 2, 4), (1, 3, 4), (3, 1, 3), (2, 3, 3), (3, 3, 2), (2, 4, 2), (3, 3, 3)):
        L = floors(a, b, c)
        for k in range(-(a - 1), b):
            n, N, al, be = params(a, b, c, k)
            cnt = np.zeros((N + 1, N + 1))
            i0 = max(0, -k)
            for h in L:
                xs = [h[i0 + m][i0 + m + k] + n - 1 - m for m in range(n)]
                for x in xs:
                    for y in xs:
                        cnt[x, y] += 1
            cnt /= len(L)
            for planted in (0, 1):
                d, e, v, err = functions(n, N, al + planted, be, 0)
                K = v[:, :n] @ v[:, :n].T
                r = np.diag(K)
                two = np.outer(r, r) - K * K
                np.fill_diagonal(two, r)
                diff = np.max(np.abs(two - cnt))
                if planted:
                    wrong.append(diff)
                else:
                    worst = max(worst, diff, err)
                    x = np.arange(N + 1)
                    cd = kappa(n, N, al, be) * (np.outer(v[:, n], v[:, n - 1]) - np.outer(v[:, n - 1], v[:, n]))
                    lhs = K * (x[:, None] - x[None, :])
                    worst = max(worst, min(np.max(np.abs(lhs - cd)), np.max(np.abs(lhs + cd))))
            seen += 1
        say('  hexagon', a, b, c, ' tilings', len(L), ' worst so far %.1e' % worst)
    say('  lines:', seen, ' worst difference %.2e' % worst, '(wanted: below 1e-9)')
    big = sum(1 for q in wrong if q > 1e-6)
    say('  control, weight with al+1: caught on', big, 'of', seen, 'lines (a line with N = n has only few states, but most must be caught)')
    if worst > 1e-9:
        FAULTS.append('ensemble does not agree with the count')
    if big < seen // 2:
        FAULTS.append('control al+1 not caught')


# ---------- 1b. the ellipse, in whole numbers ----------

def P_exact(x, s, p, q, r):
    u1, u2 = (x + q - s) * (p + s - x), x * (p + r - x)
    return (u1 + u2 - s * (q + r - s)) ** 2 - 4 * u1 * u2


def quadric(p, q, r):
    """coefficients of xx, xs, ss, x, s, 1"""
    xx, ss, one, cs = (q + r) ** 2, (p + r) ** 2, (p * q) ** 2, -2 * p * q * (p + r)
    cx = P_exact(1, 0, p, q, r) - xx - one
    xs = P_exact(1, 1, p, q, r) - xx - ss - one - cx - cs
    return xx, xs, ss, cx, cs, one


def ellipse():
    say('== 1b. v^2 - 4u^2 is of degree two and touches the six sides (whole numbers, no rounding)')
    bad = tests = 0
    far = 0.0
    for p in range(1, 8):
        for q in range(1, 8):
            for r in range(1, 8):
                xx, xs, ss, cx, cs, one = quadric(p, q, r)
                for x in range(-3, 12):
                    for s in range(-3, 12):
                        tests += 1
                        bad += P_exact(x, s, p, q, r) != xx * x * x + xs * x * s + ss * s * s + cx * x + cs * s + one
                # on x = A + B s: (coefficients in s) a double root;  on s = const the same in x
                for A, B in ((0, 0), (p + r, 0), (-q, 1), (p, 1)):
                    a2 = xx * B * B + xs * B + ss
                    a1 = 2 * xx * A * B + xs * A + cx * B + cs
                    a0 = xx * A * A + cx * A + one
                    bad += a1 * a1 != 4 * a2 * a0
                for s in (0, q + r):
                    bad += (xs * s + cx) ** 2 != 4 * xx * (ss * s * s + cs * s + one)
                tests += 6
    say('  tests', tests, ' wrong', bad)
    if bad:
        FAULTS.append('ellipse formula')


def depth(a, b, c, k, N, planted=False):
    """P / (smallest value of P) at the places of a line: 1 in the centre, 0 on the ellipse, negative outside; and that value.
    Beyond s = q the place x is counted from a border that rises, so x is shifted by s-q (planted: shift forgotten)"""
    p, q, r, s = c, b, a, a + k
    xx, xs, ss, cx, cs, one = quadric(p, q, r)
    det = 4.0 * xx * ss - xs * xs
    x0 = (-2.0 * ss * cx + xs * cs) / det
    s0 = (-2.0 * xx * cs + xs * cx) / det
    low = one + (cx * x0 + cs * s0) / 2.0
    x = np.arange(N + 1, dtype=float) + (0 if planted else max(0, s - q))
    return (xx * x * x + xs * x * s + ss * float(s) * s + cx * x + cs * float(s) + one) / low, low


# ---------- 2. constants ----------

NAMES = ['F', 'kap', 'H', 'V', 'Vw', 'E']


def one(a, b, c, k, full, table):
    """adds the constants of one line to table[(name, room)] (largest value and where)"""
    M = a + b + c
    n, N, al, be = params(a, b, c, k)
    d, e, v, err = functions(n, N, al, be, 0 if full else n - 1)
    amp = np.max(np.abs(v[:, -2:]), axis=1)
    if err > 1e-10:
        FAULTS.append('eigenvalues off %s %.1e' % ((a, b, c, k), err))

    def put(name, room, val):
        old = table.get((name, room))
        if old is None or val > old[0]:
            table[(name, room)] = (val, (a, b, c, k))
    put('F', 'all', amp.max() * sqrt(M))
    put('kap', 'all', kappa(n, N, al, be) / M)
    if N < 2:
        return
    u = np.minimum(e[:-1], e[1:])
    r = np.full(N + 1, 9.0)
    for j in (n - 1, n):
        t = np.abs(d[1:-1] - j * (j + al + be + 1.0)) / u
        r[1:-1] = np.where(r[1:-1] == 9.0, t, np.maximum(r[1:-1], t))
    B = np.nonzero(r <= 1.8)[0]
    if len(B):
        put('F', 'ratio', amp[B].max() * sqrt(M))
    deep, low = depth(a, b, c, k, N)
    vh = d[1:-1] - (n - 0.5) * (n + 0.5 + al + be)
    mine = vh * vh - 4 * e[:-1] * e[1:]
    put('ell', 'all', np.max(np.abs(mine - deep[1:-1] * low)) / float(M) ** 3)
    put('elloff', 'all', np.max(np.abs(mine - depth(a, b, c, k, N, True)[0][1:-1] * low)) / float(M) ** 3)
    deep[0] = deep[-1] = -1
    if full:
        P = v[:, :-1]
        K = P @ P.T
        rho = np.full(N + 1, np.nan)
        rho[1:-1] = np.arccos(np.clip(vh / (2 * np.sqrt(e[:-1] * e[1:])), -1, 1)) / pi
    for room in ROOMS:
        B = np.nonzero(deep >= 1 - (1 - room) ** 2)[0]
        if len(B) == 0:
            continue
        if B[-1] - B[0] + 1 != len(B):
            put('gap', room, 1)
        put('F', room, amp[B].max() * sqrt(M))
        put('len', room, len(B) / M)
        if not full:
            continue
        S = K[np.ix_(B, B)]
        put('H', room, np.max(np.abs(S) * np.abs(B[:, None] - B[None, :])))
        put('E', room, M * np.max(np.abs(np.diag(S) - rho[B])))
        put('Eoff', room, M * np.max(np.abs(np.diag(S) - rho[B] - M ** -0.8)))
        if B[-1] - B[0] + 1 != len(B) or len(B) < 2:
            continue
        m = len(B)
        Q = np.zeros((m + 1, m + 1))
        Q[1:, 1:] = np.cumsum(np.cumsum(S * S, axis=0), axis=1)
        D = np.concatenate(([0.0], np.cumsum(np.diag(S))))
        q = np.diag(Q)
        var = (D[None, :] - D[:, None]) - (q[None, :] + q[:, None] - 2 * Q)
        ln = np.arange(m + 1)[None, :] - np.arange(m + 1)[:, None]
        ok = ln >= 2
        put('V', room, np.max(var[ok] / np.log(1.0 + ln[ok])))
        ok &= ln <= 2 * sqrt(M)
        put('Vw', room, np.max(var[ok]))


def show(M, count, table):
    w = ['M=%5d lines=%6d' % (M, count)]
    w.append('F all %.3f' % table[('F', 'all')][0])
    w.append('F ratio %.3f' % table.get(('F', 'ratio'), (0,))[0])
    w.append('kap %.4f' % table[('kap', 'all')][0])
    for room in ROOMS:
        w.append('| room %.1f:' % room)
        for name in ('F', 'H', 'V', 'Vw', 'E'):
            if (name, room) in table:
                w.append('%s %.4f' % (name, table[(name, room)][0]))
        if ('gap', room) in table:
            w.append('(bulk in pieces)')
    say(' '.join(w), ' [%.0f s]' % (time.time() - T0))


def small(top):
    say('== 2. all hexagons with sides >= M/8, all lines, a <= b')
    res = {}
    for M in range(3, top + 1):
        table, count = {}, 0
        lo = max(1, -(-M // 8))
        for a in range(lo, M):
            for b in range(a, M):
                c = M - a - b
                if c < lo:
                    break
                for k in range(-(a - 1), b):
                    one(a, b, c, k, True, table)
                    count += 1
        res[M] = table
        show(M, count, table)
    return res


SHAPES = ((4, 4, 4), (3, 4, 5), (2, 4, 6), (2, 6, 4), (4, 6, 2), (2, 2, 8), (2, 8, 2), (5, 5, 2), (2, 5, 5), (3, 5, 4), (4, 5, 3))


def large(sizes, lines):
    say('== 3. shapes', SHAPES, 'times M/12, lines at most', lines, 'per hexagon')
    res = {}
    for M, full in sizes:
        table, count = {}, 0
        for s in SHAPES:
            a, b, c = (M // 12 * q for q in s)
            ks = list(range(-(a - 1), b))
            step = max(1, len(ks) // lines)
            for k in ks[::step]:
                one(a, b, c, k, full, table)
                count += 1
        res[M] = table
        show(M, count, table)
        for room in ROOMS:
            say('      worst F at', table[('F', room)][1], '; longest bulk / M = %.3f' % table[('len', room)][0],
                '; worst E at', table[('E', room)][1] if full else '-')
    return res


def slope(res, name, room, extra=0.0):
    pts = [(log(M), log(t[(name, room)][0]) + extra * log(M)) for M, t in sorted(res.items()) if (name, room) in t]
    if len(pts) < 2:
        return None
    x, y = zip(*pts)
    return float(np.polyfit(x, y, 1)[0])


def verdict(res):
    say('== 4. growth: slope of log(constant) against log M; bounded means about 0')
    for room in ROOMS:
        for name, bar in (('F', 0.03), ('H', 0.03), ('V', 0.03), ('E', 0.05)):
            s = slope(res, name, room)
            if s is None:
                continue
            good = s < bar
            say('  room %.1f  %s  slope %+.4f ' % (room, name, s), 'as wanted' if good else 'GROWS')
            if not good:
                FAULTS.append('%s grows, room %.1f, slope %.3f' % (name, room, s))
        s = slope(res, 'Vw', room)
        if s is not None:
            say('  room %.1f  Vw slope %+.4f (Vw itself should grow like log M / (2 pi^2), so a small positive number)' % (room, s))
        for name, text, s, bar in (('F', 'exponent 0.6', slope(res, 'F', room, 0.1), 0.03), ('E', 'density off by M^-0.8', slope(res, 'Eoff', room), 0.05)):
            if s is None:
                continue
            say('  control, %s: slope %+.4f ' % (text, s), 'caught' if s >= bar else 'NOT CAUGHT')
            if s < bar:
                FAULTS.append('control not caught: ' + text)
    s = slope(res, 'F', 'ratio')
    say('  control, |v| <= 1.8 u on every line, touching points included: slope %+.4f (there u is small; about 1/4 expected) ' % s, 'caught' if s >= 0.03 else 'NOT CAUGHT')
    if s < 0.03:
        FAULTS.append('control not caught: touching points')
    s = slope(res, 'F', 'all')
    say('  control, all places instead of the bulk: slope %+.4f (theory for the edge: about 1/6) ' % s, 'caught' if s >= 0.03 else 'NOT CAUGHT')
    if s < 0.03:
        FAULTS.append('control not caught: all places')
    s, w = slope(res, 'ell', 'all'), slope(res, 'elloff', 'all')
    say('  equation of the functions against the formula for the ellipse, difference / M^3: slope %+.4f (bounded wanted), largest %.3f' % (s, max(t[('ell', 'all')][0] for t in res.values())))
    say('  control, shift beyond s = q forgotten: slope %+.4f ' % w, 'caught' if w > 0.5 else 'NOT CAUGHT')
    if s > 0.1:
        FAULTS.append('ellipse does not fit the equation')
    if w <= 0.5:
        FAULTS.append('control not caught: shift')
    s = slope(res, 'kap', 'all')
    say('  kappa_n / M: slope %+.4f' % s)


mode = sys.argv[1] if len(sys.argv) > 1 else 'quick'
counting()
ellipse()
if mode == 'quick':
    small(26)
    verdict(large([(60, True), (120, True), (240, True), (480, True)], 60))
else:
    verdict(large([(120, True), (240, True), (480, True), (960, True), (1920, True), (3840, False), (7680, False)], 30))
say('ALL AS WANTED' if not FAULTS else 'NOT AS WANTED: ' + '; '.join(FAULTS[:20]))
