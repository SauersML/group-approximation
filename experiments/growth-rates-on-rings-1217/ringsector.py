"""Slowest relaxation rate of growth rules on a small ring, all eigenvalues of the exact matrix instead of an iteration.

Rule: parallel exclusion step (each particle with a free place on its right moves with probability p), before it heat-bath
exchanges for a time e at rate 1 per bond with the same equilibrium. Half filled rings of L places, functions with one wave
around the ring (f(shifted) = exp(2 pi i / L) f): one unknown per orbit of L different shifts, 2,700 for L = 18.
Printed: rate = -log of the largest modulus among all eigenvalues, times L^1.5; ratio to p = 0.5, e = 0; (ratio - 1) sqrt(L).
SETTLED means: residual times condition number of this eigenvalue is below 1e-8, and the step keeps the equilibrium to 1e-12. Otherwise no ratio is printed.
First the known case (continuous-time TASEP, rate * L^1.5 tends to about 6.509), then rows that an iteration had settled before;
if one of these checks fails, nothing else is computed. Needs numpy only. L = 18 comes last, one case after the other, until LIMIT.
"""
import itertools, math, sys, time
import numpy as np

START, LIMIT = time.time(), 60 * float(sys.argv[1]) if len(sys.argv) > 1 else 1200.0
SIZES = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [8, 10, 12, 14, 16, 18]
TASEP = {8: 7.62935, 10: 7.45278, 12: 7.31974, 14: 7.21786, 16: 7.13796}
BEFORE = {(.5, 0., 8): 4.74827, (.5, 0., 10): 4.57084, (.5, .1, 8): 5.59974, (.5, .3, 8): 7.36761, (.5, 1., 8): 14.05236, (.6, 0., 8): 6.13591}
LATER = {(.5, 0., 18): 4.25619}


class Ring:
    def __init__(self, L):
        full = (1 << L) - 1
        s = self.s = np.array(sorted(sum(1 << i for i in c) for c in itertools.combinations(range(L), L // 2)), dtype=np.int64)
        self.L, self.move = L, s & ~((s >> 1) | ((s & 1) << (L - 1))) & full
        turn = np.searchsorted(s, ((s << 1) & full) | (s >> (L - 1))); n = len(s)
        low, cur, order = np.arange(n), np.arange(n), np.zeros(n, int)
        for j in range(1, L + 1):
            cur = turn[cur]; low = np.minimum(low, cur); order[(order == 0) & (cur == np.arange(n))] = j
        self.rep = np.nonzero((low == np.arange(n)) & (order == L))[0]                         # one state per orbit of L different shifts
        self.orb, self.phase = np.full(n, -1), np.zeros(n, complex); cur = self.rep.copy()
        for j in range(L): self.orb[cur] = np.arange(len(cur)); self.phase[cur] = np.exp(2j * np.pi * j / L); cur = turn[cur]
        assert (cur == self.rep).all()
        self.row = np.full(n, -1); self.row[self.rep] = np.arange(len(self.rep))

    def matrix(self, src, tgt, val):
        """sum of val f(tgt) at src, for functions of the sector: rows and columns are the orbits"""
        ok = (self.row[src] >= 0) & (self.orb[tgt] >= 0); m = len(self.rep); at = self.row[src[ok]] * m + self.orb[tgt[ok]]; v = val[ok] * self.phase[tgt[ok]]
        return (np.bincount(at, v.real, m * m) + 1j * np.bincount(at, v.imag, m * m)).reshape(m, m)

    def bond(self, x): return (1 << x) | (1 << ((x + 1) % self.L))

    def tasep(self):
        A = 0
        for x in range(self.L):
            i = np.nonzero((self.move >> x) & 1)[0]; t = np.searchsorted(self.s, self.s[i] ^ self.bond(x)); A = A + self.matrix(i, t, np.ones(len(i))) - self.matrix(i, i, np.ones(len(i)))
        return A

    def parallel(self, p):
        src, tgt, val = np.arange(len(self.s)), self.s.copy(), np.ones(len(self.s))
        for x in range(self.L):
            can = ((self.move[src] >> x) & 1) == 1; new = src[can], tgt[can] ^ self.bond(x), val[can] * p; val = np.where(can, val * (1 - p), val)
            src, tgt, val = (np.concatenate([a, b]) for a, b in zip((src, tgt, val), new))
        return src, np.searchsorted(self.s, tgt), val

    def weight(self, p):
        w = (1.0 - p) ** (-sum((self.move >> x) & 1 for x in range(self.L)).astype(float)); return w / w.sum()

    def exchange(self, w):
        """eigenvalues and eigenvectors of the exchanges, made symmetric with the square root of the equilibrium"""
        G = 0
        for x in range(self.L):
            i = np.nonzero(((self.s >> x) & 1) != ((self.s >> ((x + 1) % self.L)) & 1))[0]; t = np.searchsorted(self.s, self.s[i] ^ self.bond(x)); r = w[t] / (w[i] + w[t]); G = G + self.matrix(i, t, r) - self.matrix(i, i, r)
        h = np.sqrt(w[self.rep]); H = h[:, None] * G / h; assert abs(H - H.conj().T).max() < 1e-12, "the exchanges are not reversible"
        return h, *np.linalg.eigh((H + H.conj().T) / 2)


def settle(A, lam):
    """residual and condition number of the eigenvalue lam, from its two eigenvectors by inverse iteration"""
    n = len(A); B = A - (lam + 1e-11 * (1 + abs(lam))) * np.eye(n); rng = np.random.default_rng(1); x = y = rng.normal(size=n) + 1j * rng.normal(size=n)
    for _ in range(3): x = np.linalg.solve(B, x); x /= np.linalg.norm(x); y = np.linalg.solve(B.conj().T, y); y /= np.linalg.norm(y)
    return np.linalg.norm(A @ x - lam * x), 1 / abs(np.vdot(y, x))


def check(name, found, known, tol):
    good = abs(found - known) < tol; print("   check", name, "found %.5f, known %.5f:" % (found, known), "AGREES" if good else "DOES NOT AGREE", flush=True)
    if not good: sys.exit("a check failed, nothing else is computed")


rings = {}
def ring(L):
    if L not in rings: rings.clear(); rings[L] = Ring(L)
    return rings[L]


print("known case: rate * L^1.5, expected limit about 6.509"); last = None
for L in [L for L in SIZES if L <= 16]:
    R = ring(L); A = R.tasep(); ev = np.linalg.eigvals(A); lam = ev[np.argmax(ev.real)]; res, cond = settle(A, lam); v = -lam.real * L ** 1.5
    print(L, "unknowns", len(A), "| %.5f" % v, "| residual %.0e, condition %.1f" % (res, cond), "| limit from two sizes %.3f" % (v - (last[1] - v) / (1 / last[0] - 1 / L) / L) if last else ""); check("TASEP L=%d" % L, v, TASEP[L], 2e-5); last = L, v
base = {}
def case(L, p, es):
    """all cases with this L and p; the exchanges are taken apart only once"""
    R = ring(L); w = R.weight(p); src, tgt, val = R.parallel(p); err = abs(np.bincount(tgt, w[src] * val, len(w)) - w).max() / w.max(); P = R.matrix(src, tgt, val); X = None
    for e in es:
        if L > 16 and time.time() - START > LIMIT: print("clock: not computed: L", L, "p", p, "e", e, flush=True); continue
        t = time.time(); M = P
        if e:
            if X is None: X = R.exchange(w)
            h, d, U = X; M = P @ ((U * np.exp(e * d)) @ U.conj().T * h / h[:, None])
        ev = np.linalg.eigvals(M); order = np.argsort(-abs(ev)); lam = ev[order[0]]; res, cond = settle(M, lam); rate = -math.log(abs(lam)); v = rate * L ** 1.5; good = res * cond < 1e-8 and err < 1e-12
        if good and (p, e) == (.5, 0.): base[L] = rate
        q = rate / base[L] if good and L in base else None
        print("L %d p %g e %g | rate*L^1.5 %.5f | ratio %s | (ratio-1)*sqrt(L) %s | %s, residual %.0e, condition %.1f | next moduli %s | equilibrium error %.0e | %.0f s" % (L, p, e, v, "%.5f" % q if q else "-", "%.4f" % ((q - 1) * L ** .5) if q else "-", "settled" if good else "NOT SETTLED", res, cond, " ".join("%.5f" % abs(ev[k]) for k in order[1:4]), err, time.time() - t), flush=True)
        if (p, e, L) in BEFORE: check("L=%d p=%g e=%g" % (L, p, e), v, BEFORE[p, e, L], 2e-5)
        if (p, e, L) in LATER: print("   the iteration had %.5f here; a smaller value now means that it had settled on another eigenvalue" % LATER[p, e, L], flush=True)


for L in SIZES:
    print("\nL =", L)
    for p, es in ((.5, (0.,)), (.6, (0.,)), (.5, (.1, .3, 1.))): case(L, p, es)
print("\nCOMPLETE, seconds", round(time.time() - START))
