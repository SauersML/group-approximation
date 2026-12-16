"""Expected degree of the free spanning forest of G and of G^2.

G: the tree in which each vertex has one parent and d children, plus a graph
K on each set of d siblings.  Finite pieces: h levels up, k levels down, free
boundary.  Networks are symmetric matrices of conductances.
The pieces lack the edges between siblings on the lowest level; the limit is
the same.  All values are floating point numbers, not exact ones.
"""
import sys


def schur(L, keep):
    n = len(L)
    L = [r[:] for r in L]
    out = [i for i in range(n) if i not in keep]
    for p in out:
        a = L[p][p]
        if a == 0:
            continue
        rp = L[p]
        for i in range(n):
            if i != p and L[i][p] != 0:
                f = L[i][p]/a
                ri = L[i]
                for j in range(n):
                    ri[j] -= f*rp[j]
        for i in range(n):
            L[i][p] = L[p][i] = 0*a
        L[p][p] = 0*a
        for i in range(n):
            L[i][i] = -sum(L[i][j] for j in range(n) if j != i)
    M = [[L[i][j] for j in keep] for i in keep]
    for i in range(len(M)):
        M[i][i] = -sum(M[i][j] for j in range(len(M)) if j != i)
    return M


def add(L, i, j, c=1):
    L[i][i] += c
    L[j][j] += c
    L[i][j] -= c
    L[j][i] -= c


def put(L, M, idx):
    for a, i in enumerate(idx):
        for b, j in enumerate(idx):
            L[i][j] += M[a][b]


def run(d, K, square, steps, one=1.0):
    """nodes: 0 = w, 1..d = u_i, d+1+d*i+j = v_ij (i, j from 0)."""
    N = 1 + d + d*d
    u = [1 + i for i in range(d)]
    v = [[1 + d + d*i + j for j in range(d)] for i in range(d)]
    E = {"parent": [], "sib": [], "grand": [], "uncle": []}
    for i in range(d):
        E["parent"].append((0, u[i]))
        for j in range(i):
            if square or (i, j) in K:
                E["sib"].append((u[j], u[i]))
        if square:
            for j in range(d):
                E["grand"].append((0, v[i][j]))
                for k in range(d):
                    if (k, i) in K:
                        E["uncle"].append((u[k], v[i][j]))
    zero = one*0
    base = [[zero]*N for _ in range(N)]
    for t in E:
        for a, b in E[t]:
            add(base, a, b, one)
    top = [0] + u
    low = [[u[i]] + v[i] for i in range(d)]
    D = [[zero]*(d+1) for _ in range(d+1)]
    for _ in range(steps):
        L = [r[:] for r in base]
        for i in range(d):
            put(L, D, low[i])
        D = schur(L, top)
    # D on {x, children}: all edges inside the descendants of x
    O = [[zero]*(d+1) for _ in range(d+1)]
    for _ in range(steps):
        L = [r[:] for r in base]
        put(L, O, top)
        for i in range(1, d):
            put(L, D, low[i])
        O = schur(L, low[0])
    L = [r[:] for r in base]
    put(L, O, top)
    for i in range(d):
        put(L, D, low[i])
    res = {}
    for t in E:
        if E[t]:
            a, b = E[t][0]
            M = schur(L, [a, b])
            res[t] = 1/M[0][0]
    sibs = 0
    for j in range(1, d):
        if square or (0, j) in K:
            M = schur(L, [u[0], u[j]])
            res['sib%d' % j] = 1/M[0][0]
            sibs += 1/M[0][0]
    # degree: one end up, d or d^2 ends down
    k = sum(1 for a, b in K if a == 0)
    deg = (1 + d)*res["parent"]
    if square:
        deg += sibs + (1 + d*d)*res["grand"]
        deg += k*(1 + d)*res["uncle"] if k else 0
    else:
        deg += sibs
    return deg, res


def sym(p):
    return set(p) | {(b, a) for a, b in p}


def cyc(d):
    return sym([(i, (i+1) % d) for i in range(d)])


def full(d):
    return {(i, j) for i in range(d) for j in range(d) if i != j}


if __name__ == "__main__":
    for name, d, K in [("tree", 4, set()), ("complete", 4, full(4)),
                       ("wheel", 4, cyc(4)), ("wheel5", 5, cyc(5)),
                       ("wheel6", 6, cyc(6))]:
        for sq in (False, True):
            for st in (8, 16):
                g, r = run(d, K, sq, st)
                print(name, "G2" if sq else "G ", st, "beta %.10f" % (g/2-1),
                      {t: round(x, 6) for t, x in r.items()})
