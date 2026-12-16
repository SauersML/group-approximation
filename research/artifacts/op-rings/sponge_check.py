# Test of the statements about the three endless sponges {4,6|4}, {6,4|4}, {6,6|3}: python3 sponge_check.py (needs numpy)
# 1 freedoms of positions that repeat, 2 the triangle and the volumes, 3 the three rows of points, 4 fans, 5 single corners
import itertools
import numpy as np

rng = np.random.default_rng(1)


def squares():
    F = set()
    odd = lambda c: sum(x % 2 for x in c)
    for c in itertools.product(range(2), repeat=3):
        for k in range(3):
            d = list(c)
            d[k] += 1
            if (odd(c) >= 2) != (odd(d) >= 2):
                i, j = [m for m in range(3) if m != k]
                f = []
                for a, b in ((0, 0), (1, 0), (1, 1), (0, 1)):
                    v = list(c)
                    v[k] += 1
                    v[i] += a
                    v[j] += b
                    f.append(tuple(v))
                F.add(tuple(f))
    return 2, F


def hex4():  # hexagons of the packing with truncated octahedra
    F = {}
    for o in ((0, 0, 0), (2, 2, 2)):
        for s in itertools.product((1, -1), repeat=3):
            f = [tuple(o[k]+s[k]*p[k] for k in range(3)) for p in itertools.permutations((0, 1, 2))]
            F[key(f, 4)] = f
    return 4, F.values()


def hex3():  # hexagons of the packing with tetrahedra and truncated tetrahedra
    base = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    fcc = [(0, 0, 0), (2, 2, 0), (2, 0, 2), (0, 2, 2)]
    P = {tuple((a+b) % 4 for a, b in zip(u, v)) for u in base for v in fcc}
    F = {}
    for v in P:
        for s in itertools.product((1, -1), repeat=2):
            n = np.array((1,)+s)
            steps = [np.array(d) for d in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, d)) == 2 and np.dot(d, n) == 0]
            for d in steps:
                c = np.array(v)+d
                f = [tuple(int(x) for x in c+e) for e in steps]
                if all(tuple(x % 4 for x in p) in P for p in f) and tuple(int(x) % 4 for x in c) not in P:
                    F[key(f, 4)] = f
    return 4, F.values()


def key(f, m):
    s = np.sum(f, 0)
    o = (s//len(f))//m*m
    return tuple(sorted(tuple(int(x) for x in np.array(p)-o) for p in f))


def system(L, F, n, dim=3):
    """unknown: corners of one period and three periods. Tiles: three corners keep their distances,
    the other corners are fixed affine combinations of these three."""
    M = L*n
    V, pairs, lin = {}, [], []

    def where(p):
        o = tuple(x//M for x in p)
        q = tuple(x % M for x in p)
        return V.setdefault(q, len(V)), o
    for t in itertools.product(range(n), repeat=3):
        for f in F:
            P = np.array([[p[k]+L*t[k] for k in range(3)] for p in f])
            g = [where(tuple(int(x) for x in p)) for p in P]
            r = next(j for j in range(2, len(P)) if np.linalg.norm(np.cross(P[1]-P[0], P[j]-P[0])) > .1)
            for a, b in ((0, 1), (0, r), (1, r)):
                pairs.append((g[a][0], g[b][0], tuple(y-x for x, y in zip(g[a][1], g[b][1]))))
            for j in range(2, len(P)):
                if j != r:
                    c = np.linalg.lstsq(np.array([P[1]-P[0], P[r]-P[0]]).T, P[j]-P[0], rcond=None)[0]
                    w = {0: 1-c[0]-c[1], 1: c[0], r: c[1], j: -1.}
                    lin.append([(g[k][0], g[k][1], v) for k, v in w.items()])
    N = len(V)
    X = np.zeros((N+3, dim))
    for q, k in V.items():
        X[k, :3] = q
    X[N:, :3] = np.eye(3)*M
    H = np.zeros((len(lin), N+3))
    for m, row in enumerate(lin):
        for k, o, v in row:
            H[m, k] += v
            for j in range(3):
                H[m, N+j] += v*o[j]
    A, B = np.array([p[0] for p in pairs]), np.array([p[1] for p in pairs])
    O = np.array([p[2] for p in pairs], float)
    E = np.zeros((len(pairs), N+3))
    r = np.arange(len(pairs))
    E[r, B] += 1
    np.add.at(E, (r, A), -1)
    E[:, N:] += O
    return X, H, E, N


def jac(X, H, E):
    D = E @ X
    J = (E[:, :, None]*D[:, None, :]).reshape(len(E), -1)
    return np.vstack([np.kron(H, np.eye(X.shape[1])), J]), D


def count(J, dim):
    s = np.linalg.eigvalsh(J.T @ J)
    return int((s < 1e-9*s[-1]).sum())-dim*(dim+1)//2


def go(name, L, F, n, dim):
    X, H, E, N = system(L, F, n, dim)
    J, D = jac(X, H, E)
    want = (D*D).sum(1)
    first, seen = count(J, dim), []
    for _ in range(3):
        Y = X.copy()
        for step in range(6):                       # six steps along freedoms, each followed by a repair
            w, U = np.linalg.eigh(jac(Y, H, E)[0].T @ jac(Y, H, E)[0])
            null = U[:, w < 1e-9*w[-1]]
            d = null @ rng.normal(size=null.shape[1])
            Z = Y+(.12*L*np.sqrt(N)*d/np.linalg.norm(d)).reshape(Y.shape)
            for _ in range(40):
                K, D = jac(Z, H, E)
                res = np.concatenate([(H @ Z).ravel(), ((D*D).sum(1)-want)/2])
                if abs(res).max() < 1e-12:
                    break
                Z = Z-np.linalg.lstsq(K, res, rcond=1e-10)[0].reshape(Y.shape)
            if abs(res).max() < 1e-10:
                Y = Z
        G = Y[N:] @ Y[N:].T
        seen.append((count(jac(Y, H, E)[0], dim), "%.0e" % abs(res).max(), np.round(G[np.triu_indices(3)]/(L*n)**2, 3).tolist()))
    print(name, "| period", n, "dim", dim, "corners", N, "| first order:", first)
    for s in seen:
        print("    freedoms %d, error %s, products of the periods %s" % s, flush=True)


def part1():
    for name, make in (("squares", squares), ("hexagons, square holes", hex4), ("hexagons, triangular holes", hex3)):
        L, F = make()
        F = [list(f) for f in F]
        for n in (1, 2):
            go(name, L, F, n, 3)


def unit(v):
    return v/np.linalg.norm(v)


def part2():
    """random triangles: squares stay squares, holes stay open, law of sines = ratio of volumes, points stay apart"""
    L, F = squares()
    worst, low, ratios, closest = 0., 9., [], 9.
    for _ in range(300):
        b = np.array([unit(v) for v in rng.normal(size=(3, 3))])
        if np.linalg.det(b) < 0:
            b[2] = -b[2]
        if np.linalg.det(b) < .02:
            continue
        a = np.array([unit(np.cross(b[(m+1) % 3], b[(m+2) % 3])) for m in range(3)])

        def f(p):
            s = np.zeros(3)
            for m in range(3):
                q, r = divmod(p[m], 2)
                s = s+q*(a[m]+b[m])+min(r, 1)*b[m]+max(r-1, 0)*a[m]
            return s
        for t in F:
            P = np.array([f(p) for p in t])
            for u in range(4):
                worst = max(worst, abs(np.linalg.norm(P[u]-P[u-1])-1), abs(np.linalg.norm(P[u]-P[u-2])-2**.5))
        side = [np.arccos(b[(m+1) % 3] @ b[(m+2) % 3]) for m in range(3)]
        angle = [np.pi-np.arccos(a[(m+1) % 3] @ a[(m+2) % 3]) for m in range(3)]
        for m in range(3):  # angles of the triangle once more, from its sides
            c = [np.cos(side[(m+k) % 3]) for k in range(3)]
            s = [np.sin(side[(m+k) % 3]) for k in range(3)]
            worst = max(worst, abs(np.cos(angle[m])-(c[0]-c[1]*c[2])/(s[1]*s[2])))
        vol = [0., 0.]
        for c in itertools.product(range(2), repeat=3):
            e = [f(tuple(c[k]+(k == m) for k in range(3)))-f(c) for m in range(3)]
            vol[sum(c) >= 2] += np.linalg.det(np.array(e))
        whole = np.linalg.det(a+b)
        worst = max(worst, abs(sum(vol)-whole))
        r = [np.sin(side[m])/np.sin(angle[m]) for m in range(3)]
        worst = max(worst, max(abs(x/(vol[0]/vol[1])-1) for x in r))
        ratios.append(vol[0]/vol[1])
        for m in range(3):
            low = min(low, np.sin(side[m]), np.sin(angle[m]))
        for _ in range(40):
            p, q = rng.uniform(0, 6, size=(2, 3))
            closest = min(closest, np.linalg.norm(f(p)-f(q))/np.linalg.norm(p-q))
    print("part 2:", len(ratios), "triangles, largest error %.1e, volume ratios from %.3f to %.2f, smallest sine %.3f, points: smallest quotient of distances %.4f" % (worst, min(ratios), max(ratios), low, closest))


def part3():
    """strips of the sponge {6,4|4} are columns, and their arrows are differences of three rows"""
    L, F = hex4()
    alpha = lambda m, i: (1-2*(i % 2))*np.eye(3)[m]
    tiles, bad, seen = 0, 0, 0
    for t in itertools.product(range(-2, 2), repeat=3):
        for f in F:
            P = np.array(f)+4*np.array(t)
            c = P.sum(0)//6
            cube = (c-1)//2
            tiles += 1
            bad += not (np.all(c % 2 == 1) and np.all(np.abs(P-c).max(1) == 1))
            for u, v in itertools.combinations(P, 2):
                if ((u-v)**2).sum() == 2:
                    m = next(k for k in range(3) if u[k] == v[k])  # the edge lies in a face at right angles to m
                    x, y = (m+1) % 3, (m+2) % 3
                    d = alpha(x, cube[x])-alpha(y, cube[y])
                    seen += 1
                    bad += not (u[m] % 2 == 0 and (np.all(u-v == d) or np.all(v-u == d)))
    ends = 0
    for _ in range(400):  # points with distance 1 between different pairs: only the octahedron, or a pair falls together
        X = rng.normal(size=(6, 3))
        E = [(p, q) for p, q in itertools.combinations(range(6), 2) if p//2 != q//2]
        for _ in range(200):
            D = np.array([X[p]-X[q] for p, q in E])
            res = ((D*D).sum(1)-1)/2
            J = np.zeros((12, 18))
            for r, (p, q) in enumerate(E):
                J[r, 3*p:3*p+3], J[r, 3*q:3*q+3] = D[r], -D[r]
            X = X-np.linalg.lstsq(J, res, rcond=1e-8)[0].reshape(6, 3)
            if abs(res).max() < 1e-13:
                break
        gap = [np.linalg.norm(X[2*k]-X[2*k+1]) for k in range(3)]
        if abs(res).max() < 1e-12 and min(gap) > 1e-4:
            ends += 1
            assert max(abs(g-2**.5) for g in gap) < 1e-6, gap
    print("part 3:", tiles, "hexagons,", seen, "edges, exceptions", bad, "| three pairs of different points:", ends, "solutions, all regular octahedra")


def part4():
    """facts (i)-(iii) about {6,6|3} in one period, the four positions of a corner, and fans"""
    L, F = hex3()
    F = [np.array(f) for f in F]
    all_tiles = [f+4*np.array(t) for f in F for t in itertools.product(range(-2, 2), repeat=3)]
    edges, corner = {}, {}
    for f in all_tiles:
        for u, v in itertools.permutations(range(6), 2):
            if ((f[u]-f[v])**2).sum() == 2:
                edges[tuple(f[u]), tuple(f[v])] = edges.get((tuple(f[u]), tuple(f[v])), 0)+1
                corner.setdefault(tuple(f[u]), set()).add(tuple(int(x) for x in f[v]-f[u]))
    inner = [c for c in corner if max(abs(x) for x in c) <= 3]
    ok = all(len(corner[c]) == 6 and all(tuple(-x for x in d) in corner[c] for d in corner[c]) for c in inner)
    ok = ok and all(n == 2 for (u, v), n in edges.items() if u in inner)
    for c in inner:  # the six edges form two opposite tetrahedra
        D = [np.array(d) for d in corner[c]]
        ok = ok and sorted(sum(int(d @ e == 1) for e in D) for d in D) == [2]*6
    u = np.array([(0, 1, 1), (1, 0, 1), (1, 1, 0)])/2**.5
    mirror = [2/3*(u[(m+1) % 3]+u[(m+2) % 3])-u[m] for m in range(3)]
    good = []
    for s in itertools.product((0, 1), repeat=3):
        v = [-(mirror[m] if s[m] else u[m]) for m in range(3)]
        if all(abs(v[m] @ v[n]-.5) < 1e-9 and abs(u[m] @ v[n]+.5) < 1e-9 for m in range(3) for n in range(3) if m != n):
            good.append(s)
    worst, used = 0., set()
    for n in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        N = np.array(n)
        levels = sorted({int(f[0] @ N) for f in all_tiles if len({int(p @ N) for p in f}) == 1})
        used.add(tuple(sorted(set(np.diff(levels)))))
        for f in all_tiles:
            h = f @ N
            ok = ok and not any(h.min() < l < h.max() for l in levels)
        for _ in range(3):
            M = [l for l in levels if rng.random() < .5]

            def fan(p):
                h, s, x = levels[0]-9, 1, 0.
                for l in M+[None]:
                    top = p @ N if l is None else min(p @ N, l)
                    if top <= h:
                        break
                    x, h = x+s*(top-h), top
                    s = -s
                return p-(p @ N)*N/3+x*N/3
            for f in all_tiles:
                G = np.array([fan(p) for p in f])
                worst = max(worst, max(abs(np.linalg.norm(G[a]-G[b])-np.linalg.norm(f[a]-f[b])) for a in range(6) for b in range(a)))
    print("part 4:", len(all_tiles), "hexagons,", len(inner), "corners, facts hold:", bool(ok), "| steps between planes", used, "| positions of a corner (mirrored vectors):", good, "| fans, largest error %.1e" % worst)


def part5():
    """freedoms of one corner alone: ring of unit vectors with given products"""
    e = np.eye(3)
    rings = {"six squares": [e[0], -e[1], e[2], -e[0], e[1], -e[2]],
             "four hexagons": [np.array(v)/2**.5 for v in ((1, 1, 0), (-1, 0, 1), (1, -1, 0), (-1, 0, -1))],
             "six hexagons": [np.array(v)/2**.5 for v in ((0, 1, 1), (-1, 0, -1), (1, 1, 0), (0, -1, -1), (1, 0, 1), (-1, -1, 0))]}
    for name, v in rings.items():
        k = len(v)
        J = np.zeros((2*k, 3*k))
        for m in range(k):
            n = (m+1) % k
            J[m, 3*m:3*m+3] = v[m]
            J[k+m, 3*m:3*m+3], J[k+m, 3*n:3*n+3] = v[n], v[m]
        print("part 5:", name, "products", [round(float(v[m] @ v[(m+1) % k]), 3) for m in range(k)], "freedoms", 3*k-np.linalg.matrix_rank(J)-3)


for part in (part2, part3, part4, part5, part1):
    part()
