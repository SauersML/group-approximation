# Dimension 9, second computation with own code and own random numbers:
# for one pair (R,S) of each weight 1..5 the system beta(S o E - X.R) = 0 has rank 404 of 405.
import itertools, sys, time
import numpy as np
P = 2147483629
rng = np.random.default_rng(917)

def rank(m):
    m = m % P; r = 0
    for c in range(m.shape[1]):
        nz = np.flatnonzero(m[r:, c])
        if not len(nz): continue
        k = r + int(nz[0]); m[[r, k]] = m[[k, r]]
        m[r] = m[r] * pow(int(m[r, c]), -1, P) % P
        q = r + 1 + np.flatnonzero(m[r + 1:, c])
        m[q] = (m[q] - m[q, c][:, None] * m[r][None, :] % P) % P
        r += 1
        if r == m.shape[0]: break
    return r

def run(n, ms):
    w = np.array([x for x in range(-(n // 2), n // 2 + 1) if x or n % 2])
    neg = [list(w).index(-x) for x in w]
    s4 = w[:, None, None, None] + w[None, :, None, None] + w[None, None, :, None] + w[None, None, None, :]
    s5 = w[:, None, None, None, None] + s4[None]
    t3 = np.array(list(itertools.combinations(range(n), 3))).T
    t2 = np.array(list(itertools.combinations(range(n), 2))).T
    def pick(y): return y[t3[0], t3[1], t3[2]][:, t2[0], t2[1]].ravel()
    for m in ms:
        u = rng.integers(0, P, (n,) * 4); u = (u + u.transpose(1, 0, 2, 3)) % P; u = (u + u.transpose(0, 1, 3, 2)) % P
        u = np.where(s4 == m, u, 0)                                        # u[b,i,c,j]
        R = (np.einsum('bicj->bcij', u) + np.einsum('cjbi->bcij', u) - np.einsum('bjci->bcij', u) - np.einsum('cibj->bcij', u)) % P
        t = rng.integers(0, P, (n,) * 5)
        t = sum(t.transpose(p + (3, 4)) for p in itertools.permutations(range(3))) % P
        t = (t + t.transpose(0, 1, 2, 4, 3)) % P; t = np.where(s5 == m, t, 0)   # t[a,b,i,c,j]
        S = (np.einsum('abicj->abcij', t) + np.einsum('acjbi->abcij', t) - np.einsum('abjci->abcij', t) - np.einsum('acibj->abcij', t)) % P
        assert not ((S + S.transpose(1, 2, 0, 3, 4) + S.transpose(2, 0, 1, 3, 4)) % P).any()
        assert not ((S + S.transpose(0, 2, 3, 1, 4) + S.transpose(0, 3, 1, 2, 4)) % P).any()
        assert not ((R + R.transpose(1, 2, 0, 3) + R.transpose(2, 0, 1, 3)) % P).any()
        cols = []
        def add(a, z):                      # tensor T with T[a] = z and 0 elsewhere, then beta
            y = np.zeros((n,) * 5, dtype=np.int64); y[a] = z
            cols.append(pick((y + y.transpose(1, 2, 0, 3, 4) + y.transpose(2, 0, 1, 3, 4)) % P))
        for a in range(n):
            for k in range(n): add(a, S[k])
        acted = []
        for p, q in itertools.combinations(range(n), 2):   # Z: e_neg[p] -> e_q, e_neg[q] -> -e_p
            out = np.zeros_like(R)
            for s in range(4):
                mv = np.moveaxis(out, s, 0); src = np.moveaxis(R, s, 0)
                mv[neg[p]] = (mv[neg[p]] + src[q]) % P; mv[neg[q]] = (mv[neg[q]] - src[p]) % P
            acted.append(out)
        for a in range(n):
            for z in acted: add(a, z)
        M = np.array(cols).T; M = M[M.any(1)]
        diag = sum(M[:, a * n + a] for a in range(n)) % P
        print("n=%d weight=%d equations=%d unknowns=%d rank=%d, E = 1 is a solution: %s" % (n, m, *M.shape, rank(M), not diag.any()), flush=True)
t0 = time.time()
run(7, [2, 3]); run(9, [1, 2, 3, 4, 5]); print("seconds", round(time.time() - t0, 1))
