# memory: under 1.5 GB; time: about 10 minutes (estimate); one core; packages: numpy, scipy
# Smallest eigenvalues, from complete lists of states.
# Part 1, corner.  States: plane partitions h(i,j) in an a x b x c box.  Form: sum over pairs that differ in one site of (f-f')^2,
#   f = 0 outside the box, so the steps out of the box count (at most one per direction: the cell behind the last cell of an axis).
#   Control: the same with Young diagrams in an R x R square; there the smallest value must fall like 1/R.
# Part 2, droplets.  States: all non-empty sets D of sites of a box, everything outside is plus.  Form:
#   sum over neutral flips (half of the neighbours of each kind) of (g-g')^2 + sum of g(D)^2 (number of flips that lower the energy).
#   Control: the same in the plane, where the smallest value must fall like 1/L.
# Part 3: the gap of the Ising model itself (heat bath) on small boxes, against the bound that part 2 gives for it.
# "exponent" = -log(value/value before)/log(size/size before): 1 means like 1/size, 0 means no fall.
import sys, time
from math import log, sqrt
import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh
from scipy.sparse.csgraph import connected_components

T0 = time.time()
FAULTS = []


def say(*w):
    print(*w, flush=True)


def lowest(H):
    n = H.shape[0]
    if n <= 300:
        w, v = np.linalg.eigh(H.toarray())
        return w[0], v[:, 0]
    w, v = eigsh(H, k=1, which='SA', tol=1e-9, ncv=min(n - 1, 40), maxiter=20000)
    return w[0], v[:, 0]


def macmahon(a, b, c):
    num, den = 1, 1
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            num *= i + j + c - 1
            den *= i + j - 1
    return num // den


def corner(a, b, c, plane=False, exits=True):
    """a x b floor, heights at most c; plane: a = 1 and the direction of a doesn't exist"""
    m = a * b
    states = []

    def fill(h, pos):
        if pos == m:
            states.append(tuple(h))
            return
        i, j = divmod(pos, b)
        top = c
        if i:
            top = min(top, h[pos - b])
        if j:
            top = min(top, h[pos - 1])
        for q in range(top + 1):
            h[pos] = q
            fill(h, pos + 1)
        h[pos] = 0
    fill([0] * m, 0)
    index = {s: i for i, s in enumerate(states)}
    want = macmahon(a, b, c)
    if len(states) != want:
        FAULTS.append('number of partitions %s: %d, not %d' % ((a, b, c), len(states), want))
    n = len(states)
    deg = np.zeros(n)
    I, J = [], []
    for s, h in enumerate(states):
        for pos in range(m):
            q = h[pos]
            if q < c and (pos < b or q < h[pos - b]) and (pos % b == 0 or q < h[pos - 1]):
                t = index[h[:pos] + (q + 1,) + h[pos + 1:]]
                I.append(s)
                J.append(t)
        if exits:
            deg[s] += (h[0] == c) + (h[b - 1] >= 1)
            if not plane:
                deg[s] += h[(a - 1) * b] >= 1
    I, J = np.array(I), np.array(J)
    np.add.at(deg, I, 1)
    np.add.at(deg, J, 1)
    one = -np.ones(len(I))
    H = (coo_matrix((one, (I, J)), shape=(n, n)) + coo_matrix((one, (J, I)), shape=(n, n)) + diags(deg)).tocsr()
    w, v = lowest(H)
    vol = np.array([sum(h) for h in states], dtype=float)
    return w, n, float(np.sum(v * v * vol))


TAB = np.array([bin(i).count('1') for i in range(1 << 16)], dtype=np.uint8)


def droplet(p, q, r, half, count_low=True):
    """box p x q x r; half = 3 (space) or 2 (plane, r = 1)"""
    sites = [(x, y, z) for x in range(p) for y in range(q) for z in range(r)]
    num = {s: i for i, s in enumerate(sites)}
    S = len(sites)
    idx = np.arange(1 << S, dtype=np.int64)
    deg = np.zeros(1 << S)
    I, J = [], []
    for s, (x, y, z) in enumerate(sites):
        nb = 0
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            t = (x + d[0], y + d[1], z + d[2])
            if t in num:
                nb |= 1 << num[t]
        g = idx & nb
        pc = TAB[g & 65535] + TAB[g >> 16]
        inside = ((idx >> s) & 1).astype(bool)
        neutral = pc == half
        low = np.where(inside, pc < half, pc > half)
        deg += neutral
        if count_low:
            deg += low
        k = idx[neutral].astype(np.int32)
        I.append(k)
        J.append(k ^ np.int32(1 << s))
    deg[0] = 99.0
    I, J = np.concatenate(I), np.concatenate(J)
    n = 1 << S
    A = coo_matrix((np.ones(len(I)), (I, J)), shape=(n, n)).tocsr()
    parts, label = connected_components(A, directed=False)
    H = (diags(deg) - A).tocsr()
    w, v = lowest(H)
    home = label[n - 1]
    pick = np.nonzero(label == home)[0]
    wf, vf = lowest(H[pick][:, pick])
    size = TAB[idx & 65535].astype(float) + TAB[idx >> 16]
    mean = float(np.sum(vf * vf * size[pick]))
    return w, wf, len(pick), parts, mean


def line(sizes, vals):
    out = []
    for i, (s, v) in enumerate(zip(sizes, vals)):
        if i:
            out.append('%.3f' % (-log(v / vals[i - 1]) / log(s / sizes[i - 1])))
    return ' '.join(out)


say('== 1. corner')
w = corner(1, 1, 1)[0]
say('  1x1x1: %.9f, by hand (5-sqrt 13)/2 = %.9f' % (w, (5 - sqrt(13)) / 2))
if abs(w - (5 - sqrt(13)) / 2) > 1e-9:
    FAULTS.append('1x1x1')
w = corner(1, 1, 1, plane=True)[0]
say('  plane 1x1: %.9f, by hand 2-sqrt 2 = %.9f' % (w, 2 - sqrt(2)))
if abs(w - (2 - sqrt(2))) > 1e-9:
    FAULTS.append('plane 1x1')
w = corner(2, 2, 2, exits=False)[0]
say('  control, steps out of the box forgotten, 2x2x2: %.2e (must be 0, not a price)' % w)
if abs(w) > 1e-9:
    FAULTS.append('closed box')

R2, V2 = [], []
for R in range(1, 11):
    w, n, vol = corner(1, R, R, plane=True)
    R2.append(R)
    V2.append(w)
    say('  plane  R=%2d states %7d value %.8f  R*value %.5f  mean size %.2f  mean size/R^2 %.3f  [%.0f s]' % (R, n, w, R * w, vol, vol / R ** 2, time.time() - T0))
say('  plane, exponents:', line(R2, V2))
R3, V3 = [], []
for R in range(1, 5):
    w, n, vol = corner(R, R, R)
    R3.append(R)
    V3.append(w)
    say('  space  R=%2d states %7d value %.8f  R*value %.5f  mean size %.2f  mean size/R^3 %.3f  [%.0f s]' % (R, n, w, R * w, vol, vol / R ** 3, time.time() - T0))
say('  space, exponents:', line(R3, V3))
say('  other boxes (value; the smallest of a cube is below all boxes inside):')
for a in range(1, 5):
    for b in range(a, 8):
        for c in range(b, 13):
            if macmahon(a, b, c) <= 60000 and not a == b == c:
                w, n, vol = corner(a, b, c)
                say('   %d x %d x %d  states %6d  value %.8f  mean size/box %.3f' % (a, b, c, n, w, vol / (a * b * c)))
say('  [%.0f s]' % (time.time() - T0))

say('== 2. droplets: all non-empty sets')
w = droplet(2, 2, 2, 3, count_low=False)[1]
say('  control, energy losses forgotten, 2x2x2: %.2e (must be 0, not a price)' % w)
if abs(w) > 1e-9:
    FAULTS.append('losses forgotten')


def report(name, box, half):
    w, wf, size, parts, mean = droplet(*box, half)
    L = max(box)
    say('  %s %-10s smallest %.8f  among the states joined to the full box %.8f (%d states, mean size %.2f)  classes %d  longest side*value %.5f  [%.0f s]'
        % (name, 'x'.join(map(str, box)), w, wf, size, mean, parts, L * w, time.time() - T0))
    return w, wf


LL, A, F = [], [], []
for L in (1, 2, 3, 4):
    w, wf = report('plane', (L, L, 1), 2)
    LL.append(L)
    A.append(w)
    F.append(wf)
say('  plane, squares, exponents: all sets', line(LL, A), '; joined to the full square', line(LL, F))
if abs(A[0] - 1) > 1e-9:
    FAULTS.append('one site')
for box in ((2, 3, 1), (2, 4, 1), (2, 6, 1), (2, 8, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1), (4, 5, 1)):
    report('plane', box, 2)
LL, A, F = [], [], []
for L in (1, 2):
    w, wf = report('space', (L, L, L), 3)
    LL.append(L)
    A.append(w)
    F.append(wf)
say('  space, cubes, exponents: all sets', line(LL, A), '; joined to the full cube', line(LL, F))
for box in ((1, 2, 2), (1, 3, 3), (1, 4, 4), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 3)):
    report('space', box, 3)
def heatbath(p, q, r, beta):
    """gap of the Ising model in a box, plus outside, each site rings at rate 1 and takes a new spin given its neighbours"""
    sites = [(x, y, z) for x in range(p) for y in range(q) for z in range(r)]
    num = {s: i for i, s in enumerate(sites)}
    S = len(sites)
    idx = np.arange(1 << S, dtype=np.int64)
    deg = np.zeros(1 << S)
    I, J, V = [], [], []
    for s, (x, y, z) in enumerate(sites):
        nb = 0
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            t = (x + d[0], y + d[1], z + d[2])
            if t in num:
                nb |= 1 << num[t]
        minus = TAB[(idx & nb) & 65535].astype(float)
        spin = 1.0 - 2.0 * ((idx >> s) & 1)
        h = spin * (6 - 2 * minus)
        rate = 1 / (1 + np.exp(2 * beta * h))
        deg += rate
        I.append(idx)
        J.append(idx ^ (1 << s))
        V.append(-np.sqrt(rate * (1 - rate)))
    n = 1 << S
    H = coo_matrix((np.concatenate(V), (np.concatenate(I), np.concatenate(J))), shape=(n, n)).tocsr() + diags(deg)
    if n <= 300:
        w = np.linalg.eigvalsh(H.toarray())
    else:
        w = np.sort(eigsh(H, k=2, which='SA', tol=1e-9, ncv=60, maxiter=20000, return_eigenvectors=False))
    return w[0], w[1]


say('== 3. from beta to temperature zero: gap of the Ising model against value/4 - (number of sites) exp(-4 beta)')
for box in ((1, 1, 1), (1, 2, 2), (2, 2, 2), (2, 2, 3)):
    price = droplet(*box, 3)[0]
    for beta in (0.5, 1.0, 1.5, 2.0, 3.0, 4.0):
        zero, gap = heatbath(*box, beta)
        low = price / 4 - np.prod(box) * np.exp(-4 * beta)
        ok = gap >= low - 1e-9 and gap <= 1 + 1e-9 and abs(zero) < 1e-7
        say('  %s beta %.1f  gap %.6f  lower bound %.6f  value %.6f  %s' % ('x'.join(map(str, box)), beta, gap, low, price, 'as wanted' if ok else 'NOT AS WANTED'))
        if not ok:
            FAULTS.append('part 3 %s %.1f' % (box, beta))
say('ALL CHECKS AS WANTED' if not FAULTS else 'NOT AS WANTED: ' + '; '.join(FAULTS))
