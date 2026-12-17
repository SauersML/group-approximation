# A second program for the same quantities, written independently of routes.cpp: triangulation and shortest paths from SciPy.
#   python3 second.py SEED R MAPS [R MAPS ...]    for each distance R one line for each network: mean of the length, standard deviation
#                                                 (standard error), mean largest distance from the segment (standard error), largest one
#   python3 second.py SEED line N MAPS            start from a line: mean of (V(y+b)-V(y))^2 divided by b (standard error over the maps)
# Written after the first results of routes.cpp were seen, to find out whether they depend on the program. Its maps are its own.
# Density 1, towns added at (0,0) and (R,0), strip of half-width 2 R^(2/3) + 20. Networks: Delaunay, Gabriel, relative neighbourhood.
import math, multiprocessing, sys
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import Delaunay, cKDTree
NAMES = ('delaunay', 'gabriel', 'rng')
def strip(r):
    return math.ceil(2 * r ** (2 / 3)) + 20
def towns(g, r, H):
    m = 20 + math.ceil(math.sqrt(r))
    n = g.poisson(2 * H * (r + 2 * m))
    return np.vstack([[0, 0], [r, 0], np.column_stack([g.uniform(-m, r + m, n), g.uniform(-H, H, n)])])
def networks(P, tree):
    T = Delaunay(P).simplices
    # every side of a triangle together with the third corner; an edge is Gabriel if no third corner lies in the disc over it
    E = np.vstack([T[:, [0, 1, 2]], T[:, [1, 2, 0]], T[:, [0, 2, 1]]])
    E[:, :2].sort(axis=1)
    inside = ((P[E[:, 2]] - P[E[:, 0]]) * (P[E[:, 2]] - P[E[:, 1]])).sum(axis=1) < 0
    key, first, back = np.unique(E[:, 0].astype(np.int64) * len(P) + E[:, 1], return_index=True, return_inverse=True)
    e = E[first, :2]
    bad = np.bincount(back.ravel(), weights=inside, minlength=len(key)) > 0
    l = np.hypot(*(P[e[:, 0]] - P[e[:, 1]]).T)
    # relative neighbourhood graph: a Gabriel edge without a town nearer to both ends than its length
    gab, keep = np.flatnonzero(~bad), []
    for part in np.array_split(gab, len(gab) // 100000 + 1):
        a, b, r = e[part, 0], e[part, 1], l[part] * (1 - 1e-12)
        d, near = tree.query(P[a], k=30)
        dq = np.linalg.norm(P[near] - P[b][:, None, :], axis=2)
        out = ((d < r[:, None]) & (dq < r[:, None]) & (near != a[:, None]) & (near != b[:, None])).any(axis=1)
        for i in np.flatnonzero(r >= d[:, -1]):                # longer than the 30 nearest towns reach
            s = np.array(tree.query_ball_point(P[a[i]], r[i])); s = s[(s != a[i]) & (s != b[i])]
            out[i] = (np.hypot(*(P[s] - P[b[i]]).T) < r[i]).any()
        keep.append(part[~out])
    for use in (np.arange(len(e)), gab, np.concatenate(keep)):
        yield coo_matrix((l[use], (e[use, 0], e[use, 1])), shape=(len(P), len(P))).tocsr()
def one(job):                                                  # one map: length and largest distance in each of the three networks
    seed, r, k = job
    P = towns(np.random.default_rng([seed, r, k]), r, strip(r))
    row = []
    for W in networks(P, cKDTree(P)):
        D, before = dijkstra(W, directed=False, indices=0, return_predecessors=True)
        q, far = 1, 0.0
        while q != 0:
            x, y = P[q]; far = max(far, math.hypot(x - min(max(x, 0), r), y)); q = before[q]
        row.append((D[1], far))
    return row
def line(job):                                                 # one map: V(y) = least cost from the towns with 0 <= x < 1 to the town nearest to (n, y)
    seed, n, k = job
    Y = math.ceil(2 * n ** (2 / 3))
    P = towns(np.random.default_rng([seed, n, k, 1]), n, Y + strip(n))
    tree, y = cKDTree(P), np.arange(-Y, Y + 1)
    goal = tree.query(np.column_stack([np.full(len(y), float(n)), y]))[1]
    start = np.flatnonzero((P[:, 0] >= 0) & (P[:, 0] < 1))
    row = []
    for W in networks(P, tree):
        V = dijkstra(W, directed=False, indices=start, min_only=True)[goal]
        row.append([((V[b:] - V[:-b]) ** 2).mean() / b for b in (2 ** i for i in range(int(math.log2(Y / 2)) + 1))])
    return row
if __name__ == '__main__':
    seed, rest = int(sys.argv[1]), sys.argv[2:]
    with multiprocessing.Pool() as pool:
        if rest[0] == 'line':
            n, maps = int(rest[1]), int(rest[2])
            v = np.array(pool.map(line, [(seed, n, k) for k in range(maps)], chunksize=1))
            for i, name in enumerate(NAMES):
                m, s = v[:, i].mean(axis=0), v[:, i].std(axis=0, ddof=1) / math.sqrt(maps)
                print('%-9s line n=%d maps=%d  ' % (name, n, maps) + '  '.join('b=%d: %.4f (%.4f)' % (2 ** j, m[j], s[j]) for j in range(len(m))), flush=True)
            rest = []
        for r, maps in zip([int(z) for z in rest[::2]], [int(z) for z in rest[1::2]]):
            v = np.array(pool.map(one, [(seed, r, k) for k in range(maps)], chunksize=1))
            for i, name in enumerate(NAMES):
                L, F = v[:, i, 0], v[:, i, 1]
                sd = L.std(ddof=1); kurt = ((L - L.mean()) ** 4).mean() / sd ** 4
                print('%-9s r=%d maps=%d mean/r %.5f  sd %.4f (%.4f)  largest distance %.3f (%.3f), at most %.1f of %d' % (name, r, maps, L.mean() / r, sd,
                      sd * math.sqrt((kurt - 1) / (4 * maps)), F.mean(), F.std(ddof=1) / math.sqrt(maps), F.max(), strip(r)), flush=True)
