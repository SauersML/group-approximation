# memory: "tiny" under 300 MB, "quick" under 1 GB, "full" under 2 GB; time: about 1, 15 and 90 minutes (estimates); one core; packages: numpy, scipy
# Monotone surfaces ("ideals": with x all y <= x) over a disk W of radius rho with a given boundary, uniform measure.  Exact: the
# surfaces are perfect matchings of a hexagonal graph, all chances are determinants of the inverse matrix.  No simulation.
#   q = direction of the mean plane, q1+q2+q3 = 1;  p, p'' two planes whose gradients (as graphs over the plane of x1,x2) differ by theta
#   across a line through o with normal angle psi;  D = theta*rho;
#   m = (p+p'')/2 - (theta/rho)(a e^2 - b t^2) - (b/2) D,   a al_ee = b al_tt,  a+b = 1/2,  al = second derivatives of the surface tension.
# Heights are measured by the number tt of steps along (1,1,1); one vertical unit is q3 of these.
#   T1  boundary = the ideal below m.     dev = largest |mean height - m + 1/2| on the rows looked at (1/2: rounding down on average; at the rim
#       the rounding alone gives up to 1/2);  in = the same over the disk of half the radius.
#       Both must stay bounded when rho grows, for each D.  spread = smallest s with P(|height at o - its mean| > s) < rho^-4.
#   T2  boundary = the ideal below min(p, p'').   drop = p(o) - 1/2 - mean height at o.  The comparison says  drop >= (b/2) D q3 - const.
#       over = largest (mean height - m + 1/2) on the rows (comparison: at most a constant).  touch = P(the surface at o reaches p).
# Controls that have to be caught: a and b exchanged in T1 (theory: the mean at o is then off by |a-b| D q3); theta so large that m isn't
# monotone, as at the smallest scales ("no ideal").
# Digits: the measure is uniform, whatever weight each of the three kinds of lozenge gets (a boundary fixes their numbers).  With the weights
# sin(pi q_i) the inverse matrix falls off slowly instead of growing exponentially.  Each solution is corrected with residuals in twice the
# digits.  The program stops at a chance outside [0,1] by more than 1e-9, at a row that misses the given height at its far end by more
# than 1e-9, at a last correction above 1e-10.  "digits": the same numbers with whole-number arithmetic of 230 and 400 bits, and with other weights.
# The rule for growth was written down before the first run: see RULE below.
# Part 0 compares everything with complete lists for small disks, and gives the exact gap of the single flips there, times rho^2.
import sys, time
from math import pi, cos, sin, sqrt, log, floor
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix, diags
from scipy.sparse.linalg import splu, eigsh, expm_multiply
from scipy.linalg import matrix_balance
from math import comb

T0 = time.time()
FAULTS = []


def say(*w):
    print(*w, flush=True)


class Lost(Exception):
    pass


LAST = [0.0, 0.0, 0.0, 0]                                                  # largest: last correction, miss at the far end, chance outside, corrections


def two_sum(a, b):
    s = a + b
    v = s - a
    return s, (a - (s - v)) + (b - v)


def dd_add(ah, al, bh, bl):
    s, e = two_sum(ah, bh)
    t, f = two_sum(al, bl)
    e = e + t
    h = s + e
    e = e - (h - s) + f
    s = h + e
    return s, e - (s - h)


class Case:
    """the planes and the saddle; theta = D/rho"""

    def __init__(self, q, psi, D, rho, swap=False):
        self.q, self.D, self.rho = q, D, rho
        th = D / rho
        c = [cos(pi * x) / sin(pi * x) for x in q]
        S = np.array([[c[0] + c[2], c[2]], [c[2], c[1] + c[2]]])           # in the coordinates along the projected axes 1, 2
        g = np.array([-q[0] / q[2], -q[1] / q[2]])
        Q = np.array([[1 - g[0], -g[1]], [-g[0], 1 - g[1]]])               # u = Q y on the mean plane
        Qi = np.linalg.inv(Q)
        al = Qi @ S @ Qi.T
        self.g, self.Qi = g, Qi
        self.n = np.array([cos(psi), sin(psi)])
        self.t = np.array([-sin(psi), cos(psi)])
        ee, tt = self.n @ al @ self.n, self.t @ al @ self.t
        self.a, self.b = 0.5 * tt / (ee + tt), 0.5 * ee / (ee + tt)
        self.ratio = ee / tt
        a, b = (self.b, self.a) if swap else (self.a, self.b)
        self.ma, self.mb = a, b
        self.th = th
        self.shift = 0.37                                                  # no lattice point lies on a plane

    def value(self, kind, y1, y2):
        e = y1 * self.n[0] + y2 * self.n[1]
        base = self.g[0] * y1 + self.g[1] * y2 + self.shift
        if kind == 'wedge':
            return base - self.th * np.abs(e) / 2
        if kind == 'plane':                                                # p, the plane that is the lower one for e > 0
            return base - self.th * e / 2
        t = y1 * self.t[0] + y2 * self.t[1]
        return base - (self.th / self.rho) * (self.ma * e * e - self.mb * t * t) - self.mb / 2 * self.D

    def real_height(self, kind, u1, u2):
        """tt with (u1+tt, u2+tt, tt) on the graph; value - tt must fall in tt; None if it doesn't (no ideal)"""
        f = lambda s: self.value(kind, u1 + s, u2 + s) - s
        mid = (self.g[0] * u1 + self.g[1] * u2 + self.shift) * self.q[2]   # on the mean plane
        lo, hi = mid - 3 * self.D - 5, mid + 3 * self.D + 5
        if np.any(f(lo) < 0) or np.any(f(hi) > 0):
            return None
        for _ in range(60):
            m = 0.5 * (lo + hi)
            up = f(m) >= 0
            lo, hi = np.where(up, m, lo), np.where(up, hi, m)
        return 0.5 * (lo + hi)


class Region:
    def __init__(self, case, kind, weights=None, raw=False):
        """all triangles whose corners lie over the disk"""
        rho, Qi = case.rho, case.Qi
        w = int(rho * (2 + 2 * max(-case.g[0], -case.g[1]))) + 4
        self.w = w
        U1, U2 = np.meshgrid(np.arange(-w, w + 1), np.arange(-w, w + 1), indexing='ij')
        y1 = Qi[0, 0] * U1 + Qi[0, 1] * U2
        y2 = Qi[1, 0] * U1 + Qi[1, 1] * U2
        ins = y1 * y1 + y2 * y2 <= rho * rho
        near = y1 * y1 + y2 * y2 <= (rho + 3) ** 2
        self.ok = True
        real = np.full(U1.shape, np.nan)
        r = case.real_height(kind, U1[near].astype(float), U2[near].astype(float))
        if r is None:
            self.ok = False
            return
        real[near] = r
        T = np.full(U1.shape, 0)
        T[near] = np.floor(r).astype(int)
        # an ideal: T(v)-T(v+e1), T(v)-T(v+e2), T(v-e1-e2)-T(v) are all 0 or 1 where v lies over the disk
        i, j = np.nonzero(ins)
        for dif in (T[i, j] - T[i + 1, j], T[i, j] - T[i, j + 1], T[i - 1, j - 1] - T[i, j]):
            if dif.min() < 0 or dif.max() > 1:
                self.ok = False
                return
        self.real, self.T, self.ins = real, T, ins
        A = ins & np.roll(ins, -1, 0) & np.roll(np.roll(ins, -1, 0), -1, 1)         # (i,j),(i+1,j),(i+1,j+1)
        B = ins & np.roll(ins, -1, 1) & np.roll(np.roll(ins, -1, 0), -1, 1)         # (i,j),(i,j+1),(i+1,j+1)
        self.A0, self.B0 = A.copy(), B.copy()
        T1 = T - np.roll(T, -1, 0) == 1                                             # lozenge on (i,j)->(i+1,j): A(i,j), B(i,j-1)
        T2 = T - np.roll(T, -1, 1) == 1                                             # on (i,j)->(i,j+1): B(i,j), A(i-1,j)
        T3 = T - np.roll(np.roll(T, -1, 0), -1, 1) == 0                             # on (i+1,j+1)->(i,j): A(i,j), B(i,j)
        # tt(v-e1-e2) - tt(v) = 1 - lozenge
        keepA = (T1 & np.roll(B, 1, 1)) | (np.roll(T2, -1, 0) & np.roll(B, -1, 0)) | (T3 & B)
        keepB = (np.roll(T1, -1, 1) & np.roll(A, -1, 1)) | (T2 & np.roll(A, 1, 0)) | (T3 & A)
        A, B = A & keepA, B & keepB
        self.A, self.B = A, B
        self.nA = -np.ones(A.shape, dtype=np.int64)
        self.nB = -np.ones(A.shape, dtype=np.int64)
        self.n = int(A.sum())
        self.nA[A] = np.arange(self.n)
        self.nB[B] = np.arange(int(B.sum()))
        if int(B.sum()) != self.n:
            FAULTS.append('triangles do not match %d %d' % (self.n, int(B.sum())))
            self.ok = False
            return
        self.L1 = T1
        if self.n == 0:
            return
        i, j = np.nonzero(A)
        self.W = weights or tuple(int(round(1000 * sin(pi * x))) for x in case.q)
        self.raw = raw
        self.near, I, J, V = [], [], [], []
        for (di, dj), wt in zip(((0, -1), (1, 0), (0, 0)), self.W):
            k = self.nB[i + di, j + dj]
            self.near.append(k)                                                       # A triangles are numbered in this order
            I.append(self.nA[i, j][k >= 0])
            J.append(k[k >= 0])
            V.append(np.full(int((k >= 0).sum()), float(wt)))
        I, J, V = np.concatenate(I), np.concatenate(J), np.concatenate(V)
        self.K = csc_matrix((V, (I, J)), shape=(self.n, self.n))
        self.lu = splu(self.K)
        self.kinds = [int((A & t).sum()) for t in (T1, np.roll(T2, -1, 0), T3)]
        if sum(self.kinds) != self.n:
            FAULTS.append('kinds of lozenges do not add up')

    def residual(self, R, xh, xl):
        """R - K X with twice the digits; X = xh + xl"""
        rh, rl = R, np.zeros_like(R)
        for k, wt in zip(self.near, self.W):
            out = k < 0
            h, l = xh[np.where(out, 0, k)], xl[np.where(out, 0, k)]
            h[out] = 0
            l[out] = 0
            c = 134217729.0 * h
            hi = c - (c - h)
            a, b = two_sum(-wt * hi, -wt * (h - hi))
            rh, rl = dd_add(rh, rl, a, b - wt * l)
        return rh, rl

    def inverse(self, cols, rows):
        """entries (B, A) of the inverse for the A triangles cols and the B triangles rows"""
        R = np.zeros((self.n, len(cols)))
        R[cols, np.arange(len(cols))] = 1
        X = self.lu.solve(R)
        if self.raw:
            return X[rows, :]
        xh, xl = X, np.zeros_like(X)
        for k in range(8):
            rh, rl = self.residual(R, xh, xl)
            d = self.lu.solve(rh + rl)
            xh, xl = dd_add(xh, xl, d, np.zeros_like(d))
            c = float(np.max(np.abs(d[rows, :]))) * self.W[0]
            if c < 1e-10:
                LAST[0], LAST[3] = max(LAST[0], c), max(LAST[3], k + 1)
                return xh[rows, :]
        raise Lost('corrections do not get small: %.1e' % c)

    def exact(self, cols, rows, bits):
        """the same in whole numbers, scale 2^bits; residuals have no rounding at all"""
        m = len(cols)
        X = np.full((self.n + 1, m), 0, dtype=object)                                 # last row: outside
        R = np.full((self.n, m), 0, dtype=object)
        R[cols, np.arange(m)] = 1 << bits
        toint = np.frompyfunc(int, 1, 1)
        for k in range(80):
            r = R.copy()
            for ix, wt in zip(self.near, self.W):
                r = r - wt * X[ix]
            big = max(abs(int(r.max())), abs(int(r.min())))
            if big < 1 << 16:
                return X[rows, :], big * 2.0 ** -bits
            sh = max(0, big.bit_length() - 50)
            d = self.lu.solve((r >> sh).astype(float)) * 2.0 ** 60
            d = toint(np.rint(d))
            X[:self.n] = X[:self.n] + ((d << (sh - 60)) if sh >= 60 else (d >> (60 - sh)))
        raise Lost('whole numbers: residual stays at %.1e' % (big * 2.0 ** -bits))

    def log_count(self):
        if not self.n:
            return 0.0
        return float(np.sum(np.log(np.abs(self.lu.U.diagonal())))) - sum(k * log(wt) for k, wt in zip(self.kinds, self.W))

    def edges(self, j):
        i = np.nonzero(self.ins[:, j])[0]
        e = np.arange(i[0], i[-1])
        a, b = self.nA[e, j], self.nB[e, j - 1]
        both = (a >= 0) & (b >= 0)
        return i[0], e, a, b, both

    def row(self, j, law_at=None):
        """mean height along the row (., j); with law_at also the exact law of the height at (law_at, j)"""
        i = np.nonzero(self.ins[:, j])[0]
        i0, i1 = i[0], i[-1]
        if i1 - i0 + 1 != len(i):
            FAULTS.append('row in pieces')
        edges = np.arange(i0, i1)
        a, b = self.nA[edges, j], self.nB[edges, j - 1]
        both = (a >= 0) & (b >= 0)
        p = np.where(both, 0.0, self.L1[edges, j].astype(float))
        G = None
        if both.any():
            G = self.W[0] * self.inverse(a[both], b[both])                            # G[r, s] = weight * inverse(B_r, A_s)
            p[both] = np.diag(G)
        if len(p):                                                                   # a row may be a single point
            outside = max(-p.min(), p.max() - 1)
            if not outside <= 1e-9:
                raise Lost('chance outside [0,1]: %.2e %.2e' % (p.min(), p.max()))
            LAST[2] = max(LAST[2], outside)
        mean = self.T[i0, j] - np.concatenate(([0.0], np.cumsum(p)))
        miss = abs(mean[-1] - self.T[i1, j])
        if not miss <= 1e-9:
            raise Lost('mean height at the far end of a row is off by %.2e' % miss)
        LAST[1] = max(LAST[1], miss)
        if law_at is None:
            return i0, i1, mean, None
        k = law_at - i0                                                              # number of edges before o
        inner = both[:k]
        m = int(inner.sum())
        top = self.T[i0, j] - int(round(p[:k][~inner].sum()))
        if m == 0:
            return i0, i1, mean, (top, np.array([1.0]))
        H = G[:m, :m]
        z = np.exp(2j * pi * np.arange(m + 1) / (m + 1))
        H = matrix_balance(H, permute=False)[0]                                      # same determinants
        d = np.array([np.linalg.det(np.eye(m) + (w - 1) * H) for w in z])
        pr = np.real(np.fft.fft(d)) / (m + 1)                                        # P(number of lozenges = 0..m); fft takes z^-n
        off = abs(top - np.sum(np.arange(m + 1) * pr) - mean[k])
        if not (pr.min() >= -1e-9 and abs(pr.sum() - 1) <= 1e-9 and off <= 1e-9):
            raise Lost('law at the centre: smallest %.1e, sum - 1 %.1e, mean off by %.1e' % (pr.min(), pr.sum() - 1, off))
        return i0, i1, mean, (top, pr)


def law_numbers(top, pr):
    """height = top - n with chance pr[n]"""
    h = top - np.arange(len(pr))
    mean = float(np.sum(h * pr))
    return h, mean, float(np.sum((h - mean) ** 2 * pr))


# ---------------------------------------------------------------- part 0
def states(reg, most):
    """all surfaces with this boundary, by single flips from the start"""
    w = reg.w
    v = [(int(a), int(b)) for a, b in zip(*np.nonzero(reg.ins))]
    pos = {x: k for k, x in enumerate(v)}
    full = []
    for (i, j) in v:                                                                 # can move only if all six triangles are inside
        if reg.A0[i, j] and reg.A0[i - 1, j] and reg.A0[i - 1, j - 1] and reg.B0[i, j] and reg.B0[i, j - 1] and reg.B0[i - 1, j - 1]:
            full.append((i, j))
    nbs = [(pos[i, j], [pos[i - 1, j], pos[i, j - 1], pos[i + 1, j + 1]], [pos[i + 1, j], pos[i, j + 1], pos[i - 1, j - 1]]) for i, j in full]
    start = tuple(int(reg.T[x]) for x in v)
    index = {start: 0}
    todo, I, J = [start], [], []
    while todo:
        s = todo.pop()
        for k, below, above in nbs:
            # new value t at v:  tt(v-e1)-t, tt(v-e2)-t in {0,1}; t-tt(v+e1), t-tt(v+e2) in {0,1}; tt(v-e1-e2)-t in {0,1}; t-tt(v+e1+e2) in {0,1}
            for t in (s[k] + 1, s[k] - 1):
                if (0 <= s[below[0]] - t <= 1 and 0 <= s[below[1]] - t <= 1 and 0 <= t - s[above[0]] <= 1 and 0 <= t - s[above[1]] <= 1
                        and 0 <= s[above[2]] - t <= 1 and 0 <= t - s[below[2]] <= 1):
                    n = s[:k] + (t,) + s[k + 1:]
                    if n not in index:
                        if len(index) >= most:
                            return None
                        index[n] = len(index)
                        todo.append(n)
                    if t > s[k]:
                        I.append(index[s])
                        J.append(index[n])
    return v, pos, index, np.array(I, dtype=int), np.array(J, dtype=int)


def part0(rhos=(1.6, 2.1, 2.6)):
    say('== 0. determinants against complete lists, and the exact gap of the single flips (each flip at rate 1/2)')
    worst, seen = 0.0, 0
    for q in ((1 / 3, 1 / 3, 1 / 3), (0.5, 0.25, 0.25), (0.25, 0.35, 0.4)):
        for rho in rhos:
            for kind, D in (('saddle', 0.5), ('wedge', 1.0)):
                case = Case(q, 0.5, D, rho)
                reg = Region(case, kind)
                if not reg.ok or reg.n == 0:
                    continue
                got = states(reg, 60000)
                if got is None:
                    continue
                v, pos, index, I, J = got
                N = len(index)
                arr = np.array(sorted(index, key=index.get), dtype=float)
                worst_here = abs(np.exp(reg.log_count()) / N - 1)
                o = (reg.w, reg.w)
                for j in sorted(set(x[1] for x in v)):
                    i0, i1, mean, law = reg.row(j, o[0] if j == o[1] else None)
                    true = np.array([arr[:, pos[i, j]].mean() for i in range(i0, i1 + 1)])
                    worst_here = max(worst_here, np.max(np.abs(true - mean)))
                    if law:
                        h, mu, var = law_numbers(*law)
                        x = arr[:, pos[o]]
                        worst_here = max(worst_here, max(abs(law[1][k] - np.mean(x == h[k])) for k in range(len(h))))
                worst = max(worst, worst_here)
                seen += 1
                gap = float('nan')
                late = ''
                if N > 2:
                    deg = np.bincount(I, minlength=N) + np.bincount(J, minlength=N)
                    A = coo_matrix((np.ones(len(I)), (I, J)), shape=(N, N))
                    H = (0.5 * (diags(deg.astype(float)) - A - A.T)).tocsr()
                    if N <= 400:
                        gap = np.linalg.eigvalsh(H.toarray())[1]
                    else:
                        gap = np.sort(eigsh(H, k=2, which='SA', tol=1e-8, maxiter=20000, return_eigenvectors=False))[1]
                    # from the highest surface: chance that o is at its highest level at the time c rho^2, against balance
                    hi = int(np.argmax(arr.sum(axis=1)))
                    x = arr[:, pos[o]]
                    good = (x >= x.max()).astype(float)
                    if good.mean() < 1:
                        p0 = np.zeros(N)
                        p0[hi] = 1
                        vals = [float(good @ expm_multiply(-H * (f * rho * rho), p0)) for f in (0.5, 1.0, 2.0, 4.0)]
                        late = ' top level at o at the times rho^2*(0.5,1,2,4): ' + ' '.join('%.4f' % z for z in vals) + '  in balance %.4f' % good.mean()
                say('  q %s rho %.1f %-6s surfaces %6d  difference %.1e  gap*rho^2 %.3f%s' % (' '.join('%.2f' % z for z in q), rho, kind, N, worst_here, gap * rho * rho, late))
    say('  cases', seen, ' worst difference %.2e (wanted: below 1e-9)' % worst)
    if worst > 1e-9 or seen < 6:
        FAULTS.append('part 0: %.2e, %d cases' % (worst, seen))


# ---------------------------------------------------------------- digits
def exact_law(X, w1, m, bits):
    """P(number of lozenges = 0..m) from the inverse in whole numbers: coefficients of det(1 + u H), then u = z - 1"""
    Hf = np.array([[float(X[r, c]) * 2.0 ** -bits * w1 for c in range(m)] for r in range(m)])
    scale = np.diag(matrix_balance(Hf, permute=False)[1])                             # powers of 2
    ex = [int(round(np.log2(x))) for x in scale]
    H = np.full((m, m), 0, dtype=object)
    for r in range(m):
        for c in range(m):
            v, t = int(X[r, c]) * w1, ex[c] - ex[r]
            H[r, c] = v << t if t >= 0 else v >> -t
    e = [1 << bits]
    M = np.full((m, m), 0, dtype=object)
    for k in range(1, m + 1):
        A = -M
        for r in range(m):
            A[r, r] += e[-1]
        M = H.dot(A) >> bits
        e.append(sum(int(M[r, r]) for r in range(m)) // k)
    return np.array([float(sum((-1) ** (k - n) * comb(k, n) * e[k] for k in range(n, m + 1))) * 2.0 ** -bits for n in range(m + 1)])


def digits(jobs):
    say('== digits: the usual numbers against whole numbers with 230 and 400 bits (69 and 120 digits), and against other weights')
    for q, deg, D, rho, kind, how in jobs:
        case = Case(q, deg * pi / 180, D, rho)
        reg = Region(case, kind)
        q2 = (q[0] + 0.03, q[1] - 0.02, q[2] - 0.01)
        other = Region(case, kind, weights=tuple(int(round(700 * sin(pi * x))) for x in q2))
        o = reg.w
        js = rows_of(reg)
        js = js if how == 'all' else [o] if how != 'three' else [js[len(js) // 4], o, js[3 * len(js) // 4]]
        dif = [0.0, 0.0, 0.0, 0.0, 0.0]                                              # chances 53/230, 230/400, other weights, law 53/400, law 230/400
        res, count = 0.0, 0
        for j in js:
            i0, e, a, b, both = reg.edges(j)
            if not both.any():
                continue
            ca, cb = a[both], b[both]
            if how == 'some':
                ca, cb = ca[::8], cb[::8]
            w1 = reg.W[0]
            G = w1 * reg.inverse(ca, cb)
            G2 = other.W[0] * other.inverse(ca, cb)
            X1, r1 = reg.exact(ca, cb, 230)
            X2, r2 = reg.exact(ca, cb, 400)
            res = max(res, r1, r2)
            n = len(ca)
            count += n
            for k in range(n):
                x1, x2 = int(X1[k, k]) * w1, int(X2[k, k]) * w1
                dif[0] = max(dif[0], abs(G[k, k] - x2 * 2.0 ** -400))
                dif[1] = max(dif[1], abs((x1 << 170) - x2) * 2.0 ** -400)
                dif[2] = max(dif[2], abs(G2[k, k] - x2 * 2.0 ** -400))
            if j == o and how != 'some':
                m = int(both[:o - i0].sum())
                if m:
                    law = reg.row(j, o)[3][1]
                    y1, y2 = exact_law(X1, w1, m, 230), exact_law(X2, w1, m, 400)
                    dif[3] = max(dif[3], np.max(np.abs(law - y2)))
                    dif[4] = max(dif[4], np.max(np.abs(y1 - y2)))
        say('  q %s psi %3.0f D %4.1f rho %5.1f %-6s chances %5d | usual - 120 digits %.1e, 69 - 120 digits %.1e, other weights - 120 digits %.1e | law at o: usual - 120 digits %.1e, 69 - 120 digits %.1e | residual %.0e  [%.0f s]'
            % (' '.join('%.2f' % z for z in q), deg, D, rho, kind, count, *dif, res, time.time() - T0))
        if not max(dif) <= 1e-9:
            raise Lost('more digits change the numbers: %s' % dif)


def old_weights():
    """planted error: all weights 1, no correction, rho 32, the case with chances like -14; one of the stops must fire"""
    got = []
    for q, deg, D in (((0.5, 0.25, 0.25), 0.0, 2.0), ((0.2, 0.3, 0.5), 0.0, 4.0), ((0.2, 0.3, 0.5), 0.0, 8.0)):
        for kind in ('saddle', 'wedge'):
            reg = Region(Case(q, deg, D, 32.0), kind, weights=(1, 1, 1), raw=True)
            try:
                for j in rows_of(reg):
                    reg.row(j, reg.w if j == reg.w else None)
            except Lost as x:
                got.append(str(x))
    say('  control, weights 1 and no correction, rho 32: stopped in %d of 6 regions; %s' % (len(got), '; '.join(got[:3])))
    if not got:
        FAULTS.append('old weights not caught')


# ---------------------------------------------------------------- parts 1 and 2
QS = ((1 / 3, 1 / 3, 1 / 3), (0.5, 0.25, 0.25), (0.25, 0.25, 0.5), (0.2, 0.3, 0.5), (0.6, 0.2, 0.2), (0.15, 0.15, 0.7))
PSIS = (0.0, 45.0, 90.0, 120.0)


def rows_of(reg):
    """up to 17 rows at the same relative places for every rho"""
    o = reg.w
    js = np.nonzero(reg.ins.any(axis=0))[0]
    lo, hi = o - int(js[0]), int(js[-1]) - o
    return sorted(set([o + int(round(k * hi / 8)) for k in range(9)] + [o - int(round(k * lo / 8)) for k in range(9)]))


# largest value at every rho from 16 on; largest rise from one rho to the next; largest rise from rho 16 to the largest rho.  Written down beforehand.
RULE = {'in': (0.30, 0.05, 0.08), 'dev': (0.65, 0.10, 0.15), 'over': (0.75, 0.10, 0.15), 'short': (0.10, 0.05, 0.08)}


def measure(case, kind):
    """largest and smallest (mean - m + 1/2) over the rows, and the law at o"""
    reg = Region(case, kind)
    if not reg.ok:
        return None
    o = reg.w
    top, bot, inner, law0, mean0 = -9e9, 9e9, 0.0, None, None
    for j in rows_of(reg):
        i0, i1, mean, law = reg.row(j, o if j == o else None)
        i = np.arange(i0, i1 + 1)
        m = case.real_height('saddle', (i - o).astype(float), np.full(len(i), float(j - o)))
        if m is None:
            return None
        d = mean - (m - 0.5)
        top, bot = max(top, d.max()), min(bot, d.min())
        y1 = case.Qi[0, 0] * (i - o) + case.Qi[0, 1] * (j - o)
        y2 = case.Qi[1, 0] * (i - o) + case.Qi[1, 1] * (j - o)
        half = y1 * y1 + y2 * y2 <= case.rho ** 2 / 4
        if half.any():
            inner = max(inner, np.max(np.abs(d[half])))
        if law:
            law0, mean0 = law, mean[o - i0]
    return top, bot, law0, mean0, reg.n, inner


def spread(law, rho):
    h, mean, var = law_numbers(*law)
    pr = law[1]
    s = 0.0
    while np.sum(pr[np.abs(h - mean) > s]) >= rho ** -4.0 and s < 200:
        s += 0.25
    return s, var


def parts(rhos, Ds, qs, psis):
    say('== 1/2. a, b from the surface tension; F = (log rho)^(3/2)')
    dev, ins, swapdev, over, short, touches = {}, {}, {}, {}, {}, {}
    none = 0
    for q in qs:
        for deg in psis:
            for D in Ds:
                for rho in rhos:
                    if D / rho > 0.5:
                        continue
                    case = Case(q, deg * pi / 180, D, rho)
                    r1 = measure(case, 'saddle')
                    if r1 is None:
                        none += 1
                        say('  q %s psi %3.0f D %4.1f rho %5.1f  no ideal below m' % (' '.join('%.2f' % z for z in q), deg, D, rho))
                        continue
                    d1 = max(abs(r1[0]), abs(r1[1]))
                    s, var = spread(r1[2], rho)
                    F = log(rho) ** 1.5
                    r2 = measure(case, 'wedge')
                    if r2 is None:
                        none += 1
                        continue
                    p_o = float(case.real_height('plane', np.zeros(1), np.zeros(1))[0])
                    drop = p_o - 0.5 - r2[3]
                    want = case.b / 2 * D * q[2]
                    h, mu, var2 = law_numbers(*r2[2])
                    touch = float(np.sum(r2[2][1][h >= floor(p_o)]))
                    key = (D, rho)
                    dev[key] = max(dev.get(key, 0), d1)
                    ins[key] = max(ins.get(key, 0), r1[5])
                    over[key] = max(over.get(key, -9), r2[0])
                    short[key] = max(short.get(key, -9), want - drop)
                    touches[key] = max(touches.get(key, 0), touch)
                    text = ''
                    if abs(case.ratio - 1) > 0.3:
                        r3 = measure(Case(q, deg * pi / 180, D, rho, swap=True), 'saddle')
                        # the wrong saddle is compared with the surface that has the wrong saddle as boundary
                        if r3 is not None:
                            pred = abs(case.a - case.b) * D * q[2]
                            swapdev.setdefault(key, []).append((pred, r3[5], r1[5]))
                            text = '  exchanged: in %.3f, theory %.3f' % (r3[5], pred)
                    say('  q %s psi %3.0f D %4.1f rho %5.1f n %6d a %.3f b %.3f | T1 dev %.3f in %.3f var %.3f spread %.2f (/F %.2f) | T2 drop %.3f >= %.3f - const, over %+.3f, touch %.2e%s  [%.0f s]'
                        % (' '.join('%.2f' % z for z in q), deg, D, rho, r1[4], case.a, case.b, d1, r1[5], var, s, s / F, drop, want, r2[0], touch, text, time.time() - T0))
    say('== 3. summary: worst case over all q and psi')
    for D in Ds:
        line = [(rho, dev[D, rho], ins[D, rho], over[D, rho], short[D, rho], touches[D, rho]) for rho in rhos if (D, rho) in dev]
        for x in line:
            say('  D %4.1f rho %5.1f  dev %.3f  in %.3f  over %+.3f  (b/2) D q3 - drop %+.3f  touch %.2e' % ((D,) + x))
    for D in Ds:
        rr = [r for r in rhos if (D, r) in dev and r >= 16]
        for name, tab in (('in', ins), ('dev', dev), ('over', over), ('short', short)):
            v = [tab[D, r] for r in rr]
            if len(v) < 2:
                continue
            most, step, total = RULE[name]
            rise = max(y - x for x, y in zip(v, v[1:]))
            bad = ('TOO LARGE ' if max(v) > most else '') + ('GROWS' if rise > step or v[-1] - v[0] > total else '')
            say('  rule, D %4.1f %-5s rho %s: %s | largest %.3f (allowed %.2f), rise to the next rho %+.3f (%.2f), in all %+.3f (%.2f)  %s'
                % (D, name, ', '.join('%.0f' % r for r in rr), ' '.join('%.3f' % x for x in v), max(v), most, rise, step, v[-1] - v[0], total, bad or 'as wanted'))
            if bad:
                FAULTS.append('%s, D %.1f: %s' % (name, D, bad))
    pts = [x for (d, r), L in swapdev.items() if r == max(rhos) for x in L]
    strong = [x for x in pts if x[0] > 0.5]
    caught = [x for x in strong if x[1] > x[2] + 0.4 * x[0]]
    say('  control, a and b exchanged, largest rho: %d cases with |a-b| D q3 > 0.5, caught: %d' % (len(strong), len(caught)))
    if not strong or len(caught) < len(strong):
        FAULTS.append('control a <-> b not caught')
    say('  digits: largest last correction %.1e (%d corrections at most), miss at the far end %.1e, outside [0,1] by %.1e' % (LAST[0], LAST[3], LAST[1], LAST[2]))
    say('  cases without an ideal below m (theta too large for this slope): %d' % none)
    steep = [Case((1 / 3, 1 / 3, 1 / 3), 0.0, 4.0 * z, z) for z in (4.0, 8.0)]
    res = [Region(c, 'saddle').ok for c in steep]
    say('  control, theta = 4, as at the smallest scales before the repair: an ideal below m exists:', res, '(must be False)')
    if any(res):
        FAULTS.append('control theta = 4 not caught')


mode = sys.argv[1] if len(sys.argv) > 1 else 'quick'
try:
    part0((1.6, 2.1) if mode == 'tiny' else (1.6, 2.1, 2.6))
    if mode == 'tiny':
        digits([(QS[1], 0.0, 2.0, 8.0, 'saddle', 'all'), (QS[3], 0.0, 4.0, 8.0, 'wedge', 'three')])
        parts((8.0, 12.0), (2.0, 4.0), QS[1:2], PSIS[:1])
        FAULTS = [x for x in FAULTS if 'control a <-> b' not in x]                    # too small for that control
    else:
        digits([(q, deg, D, rho, kind, 'all') for q, deg, D in ((QS[1], 0.0, 2.0), (QS[3], 0.0, 4.0), (QS[2], 45.0, 4.0)) for rho in (8.0, 16.0) for kind in ('saddle', 'wedge')]
               + [(QS[3], 0.0, 8.0, 16.0, 'wedge', 'all')]
               + [(QS[1], 0.0, 2.0, 32.0, 'saddle', 'three'), (QS[1], 0.0, 2.0, 32.0, 'wedge', 'three'), (QS[3], 0.0, 4.0, 32.0, 'saddle', 'three'), (QS[3], 0.0, 8.0, 32.0, 'saddle', 'three'), (QS[3], 0.0, 8.0, 32.0, 'wedge', 'three')]
               + ([(QS[1], 0.0, 2.0, 64.0, 'saddle', 'some'), (QS[3], 0.0, 8.0, 64.0, 'wedge', 'some')] if mode == 'full' else []))
        old_weights()
        parts((8.0, 16.0, 32.0, 64.0) if mode == 'full' else (8.0, 16.0, 32.0), (2.0, 4.0, 8.0), QS[:4], PSIS[:3])
except Lost as x:
    say('NO RESULT, digits lost: %s  [%.0f s]' % (x, time.time() - T0))
    sys.exit(1)
say('ALL AS WANTED' if not FAULTS else 'NOT AS WANTED: ' + '; '.join(FAULTS[:20]))
