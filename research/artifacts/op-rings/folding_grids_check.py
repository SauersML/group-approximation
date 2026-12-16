# Folding grids of parallelograms with rigid tiles. A check, not a part of any proof.
# rows a_i, columns b_j: unit vectors in the plane, angle from a_i to b_j in (0, pi).
# A folding is a choice of unit vectors a'_i, b'_j in R^n with <a'_i, b'_j> = <a_i, b_j>.
import math
import sys
import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
vec = lambda t: np.array([np.cos(t), np.sin(t)]).T
deg = math.pi/180


def formula(gam, theta, g2, sign):
    """columns at +-gam, row i at -theta_i; zigzag at +-g2 (three dimensions)"""
    s = math.sin(gam)**2/math.sin(g2)**2
    h2 = (1-s)*(1-np.cos(theta)**2/math.cos(g2)**2)
    a = np.stack([np.cos(theta)*math.cos(gam)/math.cos(g2),
                  -np.sin(theta)*math.sin(gam)/math.sin(g2), sign*np.sqrt(np.maximum(h2, 0))], 1)
    b = np.array([[math.cos(g2), e*math.sin(g2), 0] for e in (1, -1)])
    return a, b, h2


# 1. the formula in three dimensions
worst = 0
for _ in range(2000):
    gam = rng.uniform(3, 80)*deg
    theta = rng.uniform(gam+.5*deg, math.pi-gam-.5*deg, 7)
    stop = np.minimum(theta, math.pi-theta).min()
    g2 = gam+(stop-gam)*rng.uniform(0.01, 1)
    a, b, h2 = formula(gam, theta, g2, rng.choice([-1, 1], 7))
    M = vec(-theta) @ vec(np.array([gam, -gam])).T
    assert h2.min() > -1e-12
    worst = max(worst, abs(a @ b.T-M).max(), abs((a*a).sum(1)-1).max())
print("1. formula in dimension 3: 2000 grids, largest error %.1e" % worst)

# 2. dimension four: random grids with 6 row and 6 column directions
worst, least = 0, 9
for _ in range(2000):
    c = np.sort(rng.uniform(0, math.pi, 2))
    gap = min(c[1]-c[0], math.pi-c[1]+c[0])*.05
    A = vec(rng.uniform(c[0]+gap, c[1]-gap, 6))
    B = vec(rng.uniform(c[1]+gap, c[0]+math.pi-gap, 6))
    n1, n2 = (np.array([-math.sin(t), math.cos(t)]) for t in c)
    N = -(np.outer(n1, n2)+np.outer(n2, n1))/2   # zero on the two separating lines
    q = lambda S, X: np.einsum('ij,jk,ik->i', X, S, X)
    assert q(N, A).min() > 0 > q(N, B).max()
    t = 1.0
    while True:
        S = np.eye(2)+t*N
        if np.linalg.eigvalsh(S)[0] > 0 and q(S, B).max() < 1 and q(np.linalg.inv(S), A).max() < 1:
            break
        t /= 2
    w, V = np.linalg.eigh(S)
    L = V*np.sqrt(w) @ V.T
    zero = np.zeros(6)
    a = np.column_stack([A @ np.linalg.inv(L), np.sqrt(1-q(np.linalg.inv(S), A)), zero])
    b = np.column_stack([B @ L, zero, np.sqrt(1-q(S, B))])
    worst = max(worst, abs(a @ b.T-A @ B.T).max(), abs((a*a).sum(1)-1).max(), abs((b*b).sum(1)-1).max())
    least = min(least, np.linalg.svd(np.vstack([a, b]))[1][3])
print("2. dimension 4: 2000 grids 6 x 6 fold, largest error %.1e, smallest fourth singular value %.1e" % (worst, least))

# 3. three rows and three columns in dimension three: look for foldings from random starts
found = flat = 0
far = 0
for _ in range(12):
    c = np.sort(rng.uniform(0, math.pi, 2))
    while not .7 < c[1]-c[0] < math.pi-.7:
        c = np.sort(rng.uniform(0, math.pi, 2))
    A = vec(c[0]+(c[1]-c[0])*(np.array([.2, .5, .8])+rng.uniform(-.1, .1, 3)))
    B = vec(c[1]+(c[0]+math.pi-c[1])*(np.array([.2, .5, .8])+rng.uniform(-.1, .1, 3)))
    M = A @ B.T
    for _ in range(25):
        X = rng.normal(size=(6, 3))
        mu = 1e-2
        def res(X):
            return np.concatenate([(X[:3] @ X[3:].T-M).ravel(), ((X*X).sum(1)-1)/2])
        r = res(X)
        for _ in range(400):
            J = np.zeros((15, 18))
            for i in range(3):
                for j in range(3):
                    J[3*i+j, 3*i:3*i+3] = X[3+j]
                    J[3*i+j, 9+3*j:12+3*j] = X[i]
            for i in range(6):
                J[9+i, 3*i:3*i+3] = X[i]
            d = np.linalg.solve(J.T @ J+mu*np.eye(18), -J.T @ r)
            Y = X+d.reshape(6, 3)
            s = res(Y)
            if s @ s < r @ r:
                X, r, mu = Y, s, max(mu/5, 1e-14)
            else:
                mu = min(mu*4, 1e3)
            if r @ r < 1e-26:
                break
        if r @ r < 1e-22:
            found += 1
            E = np.vstack([A, B])
            gap = abs(X @ X.T-E @ E.T).max()
            far = max(far, gap)
            flat += gap < 1e-3
print("3. dimension 3, 3 x 3 directions: %d solutions found, %d of them flat, largest deviation %.1e" % (found, flat, far))

# 4. thin tiles lock: columns at +-45 degrees, rows at 45 + 45/(1+|i|) degrees
for m in (2, 8, 100):
    i = np.arange(-m, m+1)
    theta = (45+45/(1+abs(i)))*deg
    stop = 45+45/(1+m)
    a, b, h2 = formula(45*deg, theta, stop*deg, 1)
    M = vec(-theta) @ vec(np.array([45, -45])*deg).T
    worst = max(abs(a @ b.T-M).max(), abs((a*a).sum(1)-1).max())
    beyond = formula(45*deg, theta, (stop+.001)*deg, 1)[2].min()
    print("4. rows -%d..%d: zigzag from 45 to %.4f degrees, error there %.1e, least h^2 there %.1e, just beyond %.1e"
          % (m, m, stop, worst, h2.min(), beyond))
