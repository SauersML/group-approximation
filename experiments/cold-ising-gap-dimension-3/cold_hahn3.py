# memory: under 1.5 GB; time: about 40 minutes (estimate; M = 480 took 8 s); one core; packages: numpy, scipy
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
# RULE, fixed before any number for M > 480 existed.  Counted: M = 240, 480, 960, 1920, for F also 3840 and 7680.  For each of F, H, E and
# each room:  (a) the last doubling of M may add at most 3 % to F and H, 5 % to E;  (b) from M = 240 to the largest M, F and H may
# grow by at most 8 % (F over five doublings: 10 %), E by at most 12 %.  Otherwise: GROWS.  M = 60 and 120 are shown and don't count.
# Controls that have to be caught: a weight with al+1; the exponent 0.6 instead of 0.5; all places instead of the bulk;
# a density that is off by M^(-0.8); the region |v| <= 1.8 u on every line, which contains the points where the ellipse touches a side.
import sys, time
from math import sqrt, log, pi
import numpy as np
from scipy.linalg import eigh_tridiagonal

T0 = time.time()
ROOMS = (0.1, 0.2, 0.3)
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
            ks = sorted(set(-(a - 1) + round(j * (a + b - 2) / (lines - 1)) for j in range(lines)))      # same relative places for each M
            for k in ks:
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


FROM = 240


def judge(res, name, room, last, total, extra=0.0):
    """the rule; extra: planted additional power of M.  Returns (passes, growth in the last doubling, growth since FROM)"""
    Ms = [M for M in sorted(res) if M >= FROM and (name, room) in res[M]]
    v = [res[M][(name, room)][0] * M ** extra for M in Ms]
    a, b = v[-1] / v[-2] - 1, v[-1] / v[0] - 1
    return a <= last and b <= total, a, b, Ms[-1]


def verdict(res):
    say('== 4. the rule, room by room; growth in the last doubling / since M = %d' % FROM)
    F5 = 0.10
    for room in ROOMS:
        for name, last, total in (('F', 0.03, F5), ('H', 0.03, 0.08), ('E', 0.05, 0.12)):
            ok, a, b, top = judge(res, name, room, last, total)
            vals = ' '.join('%.4f' % res[M][(name, room)][0] for M in sorted(res) if (name, room) in res[M])
            say('  room %.1f  %s  %s  | last doubling %+.1f %% (allowed %+.0f), since %d %+.1f %% (allowed %+.0f), up to M = %d:  %s'
                % (room, name, vals, 100 * a, 100 * last, FROM, 100 * b, 100 * total, top, 'as wanted' if ok else 'GROWS'))
            if not ok:
                FAULTS.append('%s grows, room %.1f' % (name, room))
        vals = [res[M][('Vw', room)][0] for M in sorted(res) if ('Vw', room) in res[M]]
        say('  room %.1f  Vw, growth per doubling: ' % room + ' '.join('%.4f' % (y - x) for x, y in zip(vals, vals[1:])) + '   (free field: (log 2)/(2 pi^2) = %.4f)' % (log(2) / (2 * pi * pi)))
        say('  room %.1f  H against its bound 2 (kappa_n/M) F^2: ' % room + ' '.join('%.3f<=%.3f' % (res[M][('H', room)][0], 2 * res[M][('kap', 'all')][0] * res[M][('F', room)][0] ** 2) for M in sorted(res) if ('H', room) in res[M]))
    say('  controls, by the same rule:')
    for room in ROOMS:
        for text, name, key, extra, last, total in (('exponent 0.6', 'F', room, 0.1, 0.03, F5), ('density off by M^-0.8', 'Eoff', room, 0.0, 0.05, 0.12)):
            ok, a, b, top = judge(res, name, key, last, total, extra)
            say('    %s, room %.1f: last doubling %+.1f %%, since %d %+.1f %%  %s' % (text, room, 100 * a, FROM, 100 * b, 'NOT CAUGHT' if ok else 'caught'))
            if ok:
                FAULTS.append('control not caught: %s, room %.1f' % (text, room))
    for text, key in (('touching points included (|v| <= 1.8 u)', 'ratio'), ('all places', 'all')):
        ok, a, b, top = judge(res, 'F', key, 0.03, F5)
        say('    %s: last doubling %+.1f %%, since %d %+.1f %%  %s' % (text, 100 * a, FROM, 100 * b, 'NOT CAUGHT' if ok else 'caught'))
        if ok:
            FAULTS.append('control not caught: ' + text)
    s, w = slope(res, 'ell', 'all'), slope(res, 'elloff', 'all')
    say('    shift beyond s = q forgotten: slope %+.3f  %s   (right shift: %+.3f)' % (w, 'caught' if w > 0.5 else 'NOT CAUGHT', s))
    if s > 0.1 or w <= 0.5:
        FAULTS.append('ellipse against equation')
    say('  kappa_n / M: slope %+.4f' % slope(res, 'kap', 'all'))


counting()
ellipse()
if len(sys.argv) > 1 and sys.argv[1] == 'tiny':
    FROM = 60
    verdict(large([(60, True), (120, True), (240, True)], 9))
    say('(tiny: only to see that everything runs; the rule needs the large sizes)')
else:
    verdict(large([(60, True), (120, True), (240, True), (480, True), (960, True), (1920, True), (3840, False), (7680, False)], 41))
say('ALL AS WANTED' if not FAULTS else 'NOT AS WANTED: ' + '; '.join(FAULTS[:20]))
