"""Brute-force check of the free product identities used in the proof.
A = Z/2 x Z/2 (second factor re-randomised at every A-step), B = Z/3 (lazy).
Exact fractions. Walk on A*B, mu = al*mu_A + (1-al)*mu_B, words as normal forms.
Checks: p_n(e)-p_n(a) = u_n where u_n counts loops with no A-step at a point of A;
G = Phi_A + Phi_B - 1, U_A*Phi_A = G, Phi_A = G_A(al*z*U_A)."""
from fractions import Fraction as Fr
N = 9
al = Fr(2, 5)
# group A = pairs (x,y), B = residues mod 3 ; elements coded ('A',(x,y)) / ('B',r)
muA = {(x, y): (Fr(2, 3) if x == 0 else Fr(1, 3)) / 2 for x in (0, 1) for y in (0, 1)}
muB = {0: Fr(1, 2), 1: Fr(1, 4), 2: Fr(1, 4)}
eA, eB = (0, 0), 0
mA = lambda g, h: ((g[0] + h[0]) % 2, (g[1] + h[1]) % 2)
mB = lambda g, h: (g + h) % 3
def step(w, t, s):
    m, e = (mA, eA) if t == 'A' else (mB, eB)
    if s == e:
        return w
    if w and w[-1][0] == t:
        p = m(w[-1][1], s)
        return w[:-1] if p == e else w[:-1] + ((t, p),)
    return w + ((t, s),)
def inA(w):
    return len(w) == 0 or (len(w) == 1 and w[0][0] == 'A')
def run(killA):
    d = {(): Fr(1)}
    out = [d]
    for _ in range(N):
        n = {}
        for w, p in d.items():
            for t, mu, c in (('A', muA, al), ('B', muB, 1 - al)):
                if killA and t == 'A' and inA(w):
                    continue
                for s, q in mu.items():
                    v = step(w, t, s)
                    n[v] = n.get(v, 0) + p * c * q
        d = n
        out.append(d)
    return out
full, kill = run(False), run(True)
G = [d.get((), Fr(0)) for d in full]
Ga = [d.get((('A', (0, 1)),), Fr(0)) for d in full]
U = [d.get((), Fr(0)) for d in kill]
print("u_n = p_n(e)-p_n(a):", all(G[n] - Ga[n] == U[n] for n in range(N + 1)))
def mul(f, g):
    return [sum(f[i] * g[n - i] for i in range(n + 1)) for n in range(N + 1)]
def inv(f):
    g = [1 / f[0]]
    for n in range(1, N + 1):
        g.append(-sum(f[i] * g[n - i] for i in range(1, n + 1)) / f[0])
    return g
def ret(mu, m, e):
    d, o = {e: Fr(1)}, [Fr(1)]
    for _ in range(N):
        n = {}
        for x, p in d.items():
            for s, q in mu.items():
                n[m(x, s)] = n.get(m(x, s), 0) + p * q
        d = n
        o.append(d.get(e, Fr(0)))
    return o
def comp(c, f):
    r, pw = [Fr(0)] * (N + 1), [Fr(1)] + [Fr(0)] * N
    for k in range(N + 1):
        r = [x + c[k] * y for x, y in zip(r, pw)]
        pw = mul(pw, f)
    return r
PhiA = mul(G, inv(U))
PhiB = [x - y for x, y in zip(G, PhiA)]
PhiB[0] += 1
zA = [Fr(0)] + [al * x for x in U[:N]]
print("Phi_A = G_A(zeta_A):", PhiA == comp(ret(muA, mA, eA), zA))
UB = mul(G, inv(PhiB))
zB = [Fr(0)] + [(1 - al) * x for x in UB[:N]]
print("Phi_B = G_B(zeta_B):", PhiB == comp(ret(muB, mB, eB), zB))
print("coefficients of Phi_A, Phi_B >= 0:", min(PhiA + PhiB) >= 0)
print([float(x) for x in G[:6]], [float(x) for x in U[:6]])
