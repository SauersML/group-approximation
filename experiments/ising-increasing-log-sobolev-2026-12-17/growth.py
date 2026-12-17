"""Growth in a field and log-Sobolev rate from all plus, Ising model without field, heat-bath, rate 1 per vertex.

Graph = q groups of sizes n_1..n_q; coupling b_ij >= 0 between any vertex of group i and any other of group j.
The numbers of plus spins in the groups form a Markov chain; groups of size 1 give an arbitrary graph.
phi = increasing eigenfunction of the gap lam.  For a direction g >= 0 (one number per group) and s > 0:
   a(s) = mean of phi under mu exp(s g.M).
 grow : max over s of  s a'(s)/a(s)                (<= 1 if a is concave; any absolute bound C settles the question)
 e1   : min over s of  E_s(phi, g.M)/(lam Cov_s(phi, g.M)),  E_s = Dirichlet form in the field s g
 traj : min over t of  E(f,log f)/(2 lam Ent f),   f = density at time t from all plus (>= 1 expected)
 plus : phi(+)/sum_w <phi, s_w>                      (<= 1 expected)
Usage: growth.py SEED MINUTES
"""
import sys, time, itertools
from math import lgamma
import numpy as np

class Model:
    def __init__(self, sizes, b):
        q = len(sizes); self.sizes = np.array(sizes)
        J = np.array(list(itertools.product(*[range(m+1) for m in sizes]))); self.j = J
        self.M = M = 2*J - self.sizes; b = np.asarray(b, float)
        lb = sum(np.array([lgamma(m+1) - lgamma(k+1) - lgamma(m-k+1) for k in range(m+1)])[J[:, i]] for i, m in enumerate(sizes))
        self.H = lb + .5*np.einsum('xi,ij,xj->x', M, b, M)
        self.b = b; self.idx = {tuple(r): k for k, r in enumerate(J)}
        self.edges = []                                     # (group, lower state, upper state, field on the flipping spin)
        for i in range(q):
            lo = np.flatnonzero(J[:, i] < sizes[i]); up = J[lo].copy(); up[:, i] += 1
            hi = np.array([self.idx[tuple(r)] for r in up])
            self.edges.append((i, lo, hi, (M[lo] @ b[i]) + b[i, i]))
    def law(self, g=None):
        w = self.H if g is None else self.H + self.M @ g
        w = np.exp(w - w.max()); return w/w.sum()
    def flows(self, mu, g=None):
        """for every edge (group, lo, hi): mu(lo) * rate(lo -> hi) in the field g"""
        out = []
        for i, lo, hi, x in self.edges:
            h = 0 if g is None else g[i]
            out.append((i, lo, hi, mu[lo]*(self.sizes[i] - self.j[lo, i])*(1 + np.tanh(x + h))/2))
        return out
    def form(self, fl, f, k): return sum((c*(f[hi] - f[lo])*(k[hi] - k[lo])).sum() for i, lo, hi, c in fl)
    def spectrum(self):
        mu = self.law(); N = len(mu); A = np.zeros((N, N)); q = np.sqrt(mu)
        for i, lo, hi, c in self.flows(mu):
            A[lo, lo] += c/mu[lo]; A[hi, hi] += c/mu[hi]; o = c/(q[lo]*q[hi]); A[lo, hi] -= o; A[hi, lo] -= o
        e, Q = np.linalg.eigh(A); return mu, q, e, Q

def study(sizes, b, dirs, full=False):
    m = Model(sizes, b); mu, q, e, Q = m.spectrum(); N = len(mu); lam = e[1]
    if lam < 1e-7 or e[2] - lam < 1e-7*lam: return None
    phi = Q[:, 1]/q; phi = phi*np.sign(phi[-1]); phi = (phi - phi[::-1])/2
    r = dict(gap=lam, plus=phi[-1]/(phi*mu @ m.M).sum(), grow=0., e1=9., traj=9.)
    for g in dirs:
        g = np.asarray(g, float); L = m.M @ g
        for s in np.geomspace(1e-3, 12, 45):
            p = m.law(s*g); a = p @ phi; co = p @ (phi*L) - a*(p @ L)
            if a < 1e-9 or 1 - a/phi[-1] < 1e-7: continue
            gr = s*co/a
            if gr > r['grow']: r['grow'] = gr; r['at'] = (round(float(s), 4), [round(float(x), 3) for x in g])
            if co > 1e-9*phi[-1]: r['e1'] = min(r['e1'], m.form(m.flows(p, s*g), phi, L)/(lam*co))
    fl = m.flows(mu); c = Q[-1]/q[-1]
    if q[-1] > 1e-7:
        for t in np.geomspace(.02, 5, 25)/lam:
            f = (Q @ (c*np.exp(-e*t)))/q
            if f.min() <= 0: continue
            ent = mu @ (f*np.log(f))
            if ent < 1e-7: break
            r['traj'] = min(r['traj'], m.form(fl, f, np.log(f))/(2*lam*ent))
    return r

def main():
    seed, end = int(sys.argv[1]), time.time() + 60*float(sys.argv[2])
    rng = np.random.default_rng(seed); out = lambda *a: print(*a, flush=True)
    for n in (10, 30, 60):                                  # known picture: complete graph
        for c in (.5, .9, 1., 1.1, 1.3):
            r = study([n], [[c/n]], [[1.]]); out('complete', n, 'beta*n', c, r)
    best = dict(grow=(0., 1), e1=(9., -1), traj=(9., -1), plus=(0., 1)); cnt = 0
    while time.time() < end:
        kind = rng.choice(['graph', 'blocks'])
        if kind == 'graph':
            n = int(rng.choice([3, 4, 5, 6, 7])); sizes = [1]*n; hi = rng.choice([.5, 1., 1.6])
        else:
            n = int(rng.choice([2, 3])); sizes = [int(x) for x in rng.integers(1, 22 if n == 2 else 8, n)]; hi = None
        b = np.zeros((n, n))
        for i in range(n):
            for j in range(i, n):
                if rng.random() < .75:
                    top = hi if hi else 2.5/np.sqrt(sizes[i]*sizes[j])
                    b[i, j] = b[j, i] = 0. if (i == j and sizes[i] == 1) else rng.uniform(.01, top)
        want = rng.choice(['grow', 'e1', 'traj', 'plus']); sg = best[want][1]
        dirs = [np.ones(n)] + [rng.exponential(1, n)*(rng.random(n) < .7) + 1e-3 for _ in range(3)]
        r = study(sizes, b, dirs); v = sg*r[want] if r else -9.
        for k in range(60):                                 # climb
            if time.time() > end: break
            z = np.where(rng.random((n, n)) < .6, np.exp(rng.normal(0, .3, (n, n))), 1.); z = np.triu(z) + np.triu(z, 1).T
            d2 = [d*np.exp(rng.normal(0, .3, n)) if i else d for i, d in enumerate(dirs)]; b2 = np.minimum(b*z, 2.2)
            r2 = study(sizes, b2, d2)
            if r2 and sg*r2[want] > v: v, r, b, dirs = sg*r2[want], r2, b2, d2
        cnt += 1
        if not r: continue
        for key, (old, s) in list(best.items()):
            if s*r[key] > s*old + 1e-6:
                best[key] = (r[key], s)
                out(key, '%.7f' % r[key], 'sizes', sizes, 'b', [[round(float(x), 6) for x in row] for row in b], r)
    out('starts', cnt, {k: round(float(v[0]), 7) for k, v in best.items()})
main()
