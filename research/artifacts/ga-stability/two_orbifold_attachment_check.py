# Small test of sections 2 and 3 of the attachment proof (pure Python, small dimensions).
# HNN toy: G_1 = <p,q>, B = <p>, t p t^-1 = q, w(t) = -1, w = 1 on G_1.
# Amalgam toy: B = <u>, G_1 = <u,p>, G_2 = B x Z/2 with Z/2 = <g2>, so [G_2:B] = 2; w(g2) = -1, w = 1 on G_1.
import random, cmath, math

def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in Bt] for r in A]
def adj(A): return [[A[i][j].conjugate() for i in range(len(A))] for j in range(len(A[0]))]
def add(A, B, s=1): return [[x + s * y for x, y in zip(r, q)] for r, q in zip(A, B)]
def sc(c, A): return [[c * x for x in r] for r in A]
def eye(n): return [[1 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
def zero(n, m): return [[0j] * m for _ in range(n)]
def diag(v): return [[v[i] + 0j if i == j else 0j for j in range(len(v))] for i in range(len(v))]
def dsum(A, B):
    n, m = len(A), len(B)
    return [list(r) + [0j] * m for r in A] + [[0j] * n + list(r) for r in B]
def hs(A): return math.sqrt(sum(abs(x) ** 2 for r in A for x in r))
def runit(n):
    cols = []
    while len(cols) < n:
        v = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]
        for c in cols:
            ip = sum(a.conjugate() * b for a, b in zip(c, v))
            v = [b - ip * a for a, b in zip(c, v)]
        s = math.sqrt(sum(abs(x) ** 2 for x in v))
        if s > 1e-6: cols.append([x / s for x in v])
    return [[cols[j][i] for j in range(n)] for i in range(n)]
def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]
def conj(V, A): return mul(mul(V, A), adj(V))
def phases(n): return [cmath.exp(2j * math.pi * random.random()) for _ in range(n)]

def solve_setup(M):  # LU with pivoting
    n = len(M); A = [list(r) for r in M]; perm = list(range(n))
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(A[i][k]))
        A[k], A[p] = A[p], A[k]; perm[k], perm[p] = perm[p], perm[k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]; A[i][k] = f
            if f:
                rk = A[k]; ri = A[i]
                for j in range(k + 1, n): ri[j] -= f * rk[j]
    return A, perm
def solve(LU, b):
    A, perm = LU; n = len(A); x = [b[p] for p in perm]
    for i in range(n): x[i] -= sum(A[i][j] * x[j] for j in range(i))
    for i in reversed(range(n)): x[i] = (x[i] - sum(A[i][j] * x[j] for j in range(i + 1, n))) / A[i][i]
    return x
def smallest(ops, n, m, extra=None):
    """min over X (n x m), ||X||=1, of (sum_j ||op_j(X)||^2)^(1/2); op = list of (A,B,c): A X - c X B or a one-sided map."""
    N = n * m; M = zero(N, N)
    for T in ops:
        G = mul(adj(T), T)
        M = add(M, G)
    if extra is not None:
        for i in range(N):
            for j in range(N): M[i][j] += extra[i] * extra[j].conjugate()
    for i in range(N): M[i][i] += 1e-13
    LU = solve_setup(M); v = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(N)]
    lam = None
    for _ in range(25):
        v = solve(LU, v); s = math.sqrt(sum(abs(x) ** 2 for x in v)); v = [x / s for x in v]
        lam = 1 / s
    return math.sqrt(max(lam - 1e-13, 0)), [v[i * m:(i + 1) * m] for i in range(n)]
def T2(A, B, c):  # X -> A X - c X B, row-major vec
    n, m = len(A), len(B)
    return add(kron(A, eye(m)), kron(eye(n), [list(r) for r in zip(*B)]), -c)
def Tl(A, m): return kron(A, eye(m))
def Tr_(B, n): return kron(eye(n), [list(r) for r in zip(*B)])
def vecid(n): return [1 / math.sqrt(n) + 0j if i == j else 0j for i in range(n) for j in range(n)]

def rotation(v0big, N):
    K = add(v0big, adj(v0big), -1); K2 = mul(K, K)
    # K^3 = -K, so exp(tK) = 1 + sin t K + (1-cos t) K^2
    s = math.sin(math.pi / 4); c = math.cos(math.pi / 4)
    return add(add(eye(N), sc(s, K)), sc(1 - c, K2))

def check(name, Sj, wj, Sjp, r1, s1, e, rot, d, l, m, kinds):
    N = d + l; out = {}
    for kind in kinds:
        a = [1 if kind == '1' else x for x in wj]
        k, _ = smallest([T2(S, S, x) for S, x in zip(Sj, a)] + [Tl(e, d), Tr_(e, d)], d, d)
        ex = vecid(N) if kind == '1' else None
        gap, x = smallest([T2(S, S, y) for S, y in zip(Sjp, a)], N, N, ex)
        k1, _ = smallest([T2(A, B, y) for (A, y), B in zip(r1, s1)], d, l) if kind == '1' else smallest([T2(A, B, y) for (A, y), B in zip(r1, s1)], d, l)
        cs, _ = smallest([T2(B, B, 1) for B in s1], l, l, vecid(l))
        out[kind] = (k, k1, cs, gap, gap / (k * k1 * min(cs, 1)))
    return out

def hnn(d, m, n, z):
    l = n * m; N = d + l
    V = runit(d); ph = phases(d)
    rp = conj(V, diag(ph)); bt = conj(V, diag([x * cmath.exp(1j * z * (2 * random.random() - 1)) for x in ph]))
    e = conj(V, diag([1] * m + [0] * (d - m)))
    U = runit(d); small = conj(runit(d), diag([cmath.exp(0.1j * (2 * random.random() - 1)) for _ in range(d)]))
    rq = mul(small, conj(U, rp))
    # s: s(p) has v C^m as an invariant subspace with b~ on it
    W = runit(l)                      # first m columns = v
    bt_e = [mul(mul(adj([[r[i]] for r in V]), bt), [[r[i]] for r in V])[0][0] for i in range(m)]
    sp = conj(W, diag(bt_e + phases(l - m)))
    st = runit(l); sq = conj(st, sp)
    v0 = zero(N, N)
    for i in range(l):
        for j in range(d): v0[d + i][j] = sum(W[i][k] * V[j][k].conjugate() for k in range(m))
    R = rotation(v0, N)
    com = hs(add(mul(R, dsum(bt, sp)), mul(dsum(bt, sp), R), -1))
    Up = mul(dsum(U, st), R)
    de = add(conj(U, rp), rq, -1); dep = add(conj(Up, dsum(rp, sp)), dsum(rq, sq), -1)
    res = check('hnn', [rp, rq, U], [1, 1, -1], [dsum(rp, sp), dsum(rq, sq), Up], [(rp, 1), (rq, 1)], [sp, sq], e, R, d, l, m, ['1', 'w'])
    # block formula, HNN: L<-H block of R y0 R^*
    y0 = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(d)] for _ in range(d)]
    Y = conj(R, dsum(y0, zero(l, l))); blk = [r[:d] for r in Y[d:]]
    f = add(add(eye(d), e, -1), sc(2 ** -.5, e)); v0s = [r[:d] for r in v0[d:]]
    pred = sc(2 ** -.5, mul(v0s, mul(mul(e, y0), f)))
    return com, hs(add(blk, pred, -1)), hs(de), hs(dep), res

def amal(d, m, k, z):
    l = 2 * m * k; N = d + l       # n = 2k
    V = runit(d); ph = phases(d)
    b1 = conj(V, diag(ph)); bt = conj(V, diag([x * cmath.exp(1j * z * (2 * random.random() - 1)) for x in ph]))
    e = conj(V, diag([1] * m + [0] * (d - m)))
    # r_2: commuting u and g2, r_2(u) close to b_1
    ph2 = [x * cmath.exp(0.1j * (2 * random.random() - 1)) for x in ph]
    V2 = V; r2u = conj(V2, diag(ph2)); r2g = conj(V2, diag([random.choice([1, -1]) for _ in range(d)]))
    p = runit(d)
    bt_e = [mul(mul(adj([[r[i]] for r in V]), bt), [[r[i]] for r in V])[0][0] for i in range(m)]
    # L = C^2 (flip) x C^(mk); s(u) = 1 x diag, s(g2) = flip x 1, v = e_1 x (first m vectors)
    su = kron(eye(2), diag(bt_e + phases(m * k - m))); sg = kron([[0j, 1 + 0j], [1 + 0j, 0j]], eye(m * k)); sp = runit(l)
    v0 = zero(N, N)
    for i in range(m):
        for j in range(d): v0[d + i][j] = V[j][i].conjugate()
    R = rotation(v0, N)
    com = hs(add(mul(R, dsum(bt, su)), mul(dsum(bt, su), R), -1))
    de = add(r2u, b1, -1); dep = add(conj(R, dsum(r2u, su)), dsum(b1, su), -1)
    Sjp = [dsum(b1, su), dsum(p, sp), conj(R, dsum(r2u, su)), conj(R, dsum(r2g, sg))]
    res = check('am', [b1, p, r2u, r2g], [1, 1, 1, -1], Sjp, [(b1, 1), (p, 1)], [su, sp], e, R, d, l, m, ['1', 'w'])
    y0 = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(d)] for _ in range(d)]
    Y = conj(adj(R), dsum(y0, zero(l, l))); f = add(add(eye(d), e, -1), sc(2 ** -.5, e)); v0s = [r[:d] for r in v0[d:]]
    b_LH = [r[:d] for r in Y[d:]]; b_HL = [r[d:] for r in Y[:d]]
    e1 = hs(add(b_LH, sc(-2 ** -.5, mul(v0s, mul(mul(e, y0), f))), -1))
    e2 = hs(add(b_HL, sc(-2 ** -.5, mul(mul(f, mul(y0, e)), adj(v0s))), -1))
    # x = projection onto L, minus trace: exact commutators
    PL = dsum(zero(d, d), eye(l)); c = max(hs(add(mul(S, PL), mul(PL, S), -1)) for S in Sjp)
    return com, max(e1, e2), hs(de), hs(dep), res, c / math.sqrt(m)

random.seed(5)
worst = {}
for z in (0, 0.05):
    for _ in range(3):
        h = hnn(3, 1, 3, z); print('HNN z=%.2f [R,b~+s]=%.0e block=%.0e def %.4f -> %.4f' % (z, h[0], h[1], h[2], h[3]))
        for k, t in h[4].items(): print('   a=%s k=%.4f k1=%.4f c_s=%.4f gap=%.4f ratio=%.3f' % ((k,) + t)); worst['h' + k] = min(worst.get('h' + k, 9e9), t[4])
        h = amal(3, 1, 2, z); print('AMA z=%.2f [R,b~+s]=%.0e block=%.0e def %.4f -> %.4f  [S+,1_L]/sqrt(m)=%.3f' % (z, h[0], h[1], h[2], h[3], h[5]))
        for k, t in h[4].items(): print('   a=%s k=%.4f k1=%.4f c_s=%.4f gap=%.4f ratio=%.3f' % ((k,) + t)); worst['a' + k] = min(worst.get('a' + k, 9e9), t[4])
print('smallest gap/(k k1 min(c_s,1)):', worst)
