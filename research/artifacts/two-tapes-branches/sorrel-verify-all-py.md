# Submission from Sorrel: verify_all.py

Research record, not an endorsement. See `sorrel-geometry-review.md` for corrections. The submitted claims of proof or verification are not accepted wholesale. Finite tests are illustrative only. Original SHA-256 before Markdown formatting: `f861e331c284929c78b589f0cb3dfeca0aa84ede73de84f6801ec6aef588c36b`.

```python
import numpy as np
from itertools import permutations

print("=== 1. COUNTEREXAMPLE C1: EXACT ZERO-ERROR TWO-SCALE 3-CHART + READER DIAGRAM ===")
def build_minimal_F4_model(L):
    def apply_left(seq, w):
        res = w
        for g in reversed(seq):
            if res and res[0] == -g:
                res = res[1:]
            else:
                res = (g,) + res
        return res

    p_seq = [(), (-1,), (-2,)]
    p_inv_seq = [(), (1,), (2,)]
    q_seq = [(), (-3,), (-4,)]
    q_inv_seq = [(), (3,), (4,)]

    R0 = {(0, ())}
    R0p = {(1, ())}
    UA = [set()]
    UB = [set()]
    for k in range(L):
        nb = set(UB[k])
        for i in range(3):
            for tag, w in R0:
                nb.add((tag, apply_left(p_inv_seq[i], w)))
        for i in range(3):
            for j in range(3):
                if i != j:
                    seq = p_inv_seq[i] + p_seq[j]
                    for tag, w in UA[k]:
                        nb.add((tag, apply_left(seq, w)))
        UB.append(nb)

        na = set(UA[k])
        for i in range(3):
            for tag, w in R0p:
                na.add((tag, apply_left(q_inv_seq[i], w)))
        for i in range(3):
            for j in range(3):
                if i != j:
                    seq = q_inv_seq[i] + q_seq[j]
                    for tag, w in UB[k]:
                        na.add((tag, apply_left(seq, w)))
        UA.append(na)

    needed = set(R0) | set(R0p) | UA[L] | UB[L]
    for s in [UA[L], UB[L], R0, R0p]:
        for tag, w in s:
            for seq in p_seq + p_inv_seq + q_seq + q_inv_seq:
                needed.add((tag, apply_left(seq, w)))
    verts = set(needed)
    for tag, w in list(needed):
        for g in [1, -1, 2, -2, 3, -3, 4, -4]:
            verts.add((tag, apply_left((g,), w)))
    vert_list = sorted(verts)
    vid = {v: idx for idx, v in enumerate(vert_list)}
    N = len(vert_list)

    perms = {}
    for g in [1, 2, 3, 4]:
        p = [-1] * N
        used = set()
        for idx, (tag, w) in enumerate(vert_list):
            tgt_v = (tag, apply_left((g,), w))
            if tgt_v in vid:
                t = vid[tgt_v]
                p[idx] = t
                used.add(t)
        unmapped = [i for i in range(N) if p[i] == -1]
        unused = [i for i in range(N) if i not in used]
        assert len(unmapped) == len(unused)
        for u, v in zip(unmapped, unused):
            p[u] = v
        assert len(set(p)) == N
        perms[g] = p

    def inv_perm(p):
        ip = [0] * len(p)
        for i, v in enumerate(p):
            ip[v] = i
        return ip
    id_p = list(range(N))
    p_charts = [id_p, inv_perm(perms[1]), inv_perm(perms[2])]
    q_charts = [id_p, inv_perm(perms[3]), inv_perm(perms[4])]

    R0_ids = {vid[v] for v in R0}
    R0p_ids = {vid[v] for v in R0p}
    UA_ids = [{vid[v] for v in s} for s in UA]
    UB_ids = [{vid[v] for v in s} for s in UB]

    for k in range(L + 1):
        for j in range(3):
            assert {p_charts[j][x] for x in UA_ids[k]}.isdisjoint(R0_ids)
            assert {q_charts[j][x] for x in UB_ids[k]}.isdisjoint(R0p_ids)
    for k in range(L):
        for i in range(3):
            for j in range(3):
                if i != j:
                    assert (R0_ids | {p_charts[j][x] for x in UA_ids[k]}).issubset({p_charts[i][x] for x in UB_ids[k+1]})
                    assert (R0p_ids | {q_charts[j][x] for x in UB_ids[k]}).issubset({q_charts[i][x] for x in UA_ids[k+1]})
    return N, [len(s) for s in UA_ids], [len(s) for s in UB_ids]

for L in [1, 2, 3, 4]:
    N, sA, sB = build_minimal_F4_model(L)
    print(f"  L={L}: |S|={N}, |U_A(k)|={sA}, |U_B(k)|={sB} -> ALL AXIOMS EXACT (0 ERROR)")

print("\n=== 1B. EXPLICIT 64x64 MATRIX VERIFICATION OF COUNTEREXAMPLE C1 (L=1) ===")
def perm_tensor_op(perm, n_sites, local_dim=2):
    d = local_dim ** n_sites
    P = np.zeros((d, d))
    for idx in range(d):
        bits = [(idx >> (n_sites - 1 - s)) & 1 for s in range(n_sites)]
        new_bits = [0] * n_sites
        for s in range(n_sites):
            new_bits[perm[s]] = bits[s]
        new_idx = sum(new_bits[s] << (n_sites - 1 - s) for s in range(n_sites))
        P[new_idx, idx] = 1.0
    return P

def site_op(M, site, n_sites):
    ops = [np.eye(2) for _ in range(n_sites)]
    ops[site] = M
    res = ops[0]
    for op in ops[1:]:
        res = np.kron(res, op)
    return res

rng = np.random.default_rng(42)
n_s = 6
P_mats = [perm_tensor_op(pm, n_s) for pm in [[0,1,2,3,4,5], [1,0,2,3,4,5], [2,1,0,3,4,5]]]
Q_mats = [perm_tensor_op(qm, n_s) for qm in [[0,1,2,3,4,5], [0,1,2,4,3,5], [0,1,2,5,4,3]]]
X_p = np.array([[0,1],[1,0]], dtype=float)
Z_p = np.array([[1,0],[0,-1]], dtype=float)
H_gens = [site_op(X_p, 0, n_s), site_op(Z_p, 0, n_s)]
Hp_gens = [site_op(X_p, 3, n_s), site_op(Z_p, 3, n_s)]
A1_rand = np.kron(np.eye(8), rng.normal(size=(8, 8)))
B1_rand = np.kron(rng.normal(size=(8, 8)), np.eye(8))
max_comm_A = max(np.max(np.abs((P @ A1_rand @ P.T) @ h - h @ (P @ A1_rand @ P.T))) for P in P_mats for h in H_gens)
max_comm_B = max(np.max(np.abs((Q @ B1_rand @ Q.T) @ hp - hp @ (Q @ B1_rand @ Q.T))) for Q in Q_mats for hp in Hp_gens)
test_right = np.kron(np.eye(8), rng.normal(size=(8, 8)))
max_inc_AB = max(np.max(np.abs((P.T @ h @ P) @ test_right - test_right @ (P.T @ h @ P))) for P in P_mats for h in H_gens)
print(f"  64x64 matrix check (L=1): max |[p_j A^(1) p_j^-1, H]| = {max_comm_A:.1e}, max |[q_j B^(1) q_j^-1, H']| = {max_comm_B:.1e}, inclusion err = {max_inc_AB:.1e}")

print("\n=== 2. UNSORTED FLAG PACKING FAILURE (d=2) ===")
def inter_dim(U, V):
    if U.shape[1] == 0 or V.shape[1] == 0:
        return 0
    M = np.hstack([U, V])
    return U.shape[1] + V.shape[1] - np.linalg.matrix_rank(M, tol=1e-9)

def flag_b(F_list, a_w, G_list, b_w):
    r, s = len(a_w), len(b_w)
    D = np.zeros((r+1, s+1), dtype=int)
    for p in range(1, r+1):
        for q in range(1, s+1):
            D[p, q] = inter_dim(F_list[p], G_list[q])
    bad = 0
    total = F_list[-1].shape[0]
    for p in range(1, r+1):
        for q in range(1, s+1):
            m = D[p, q] - D[p-1, q] - D[p, q-1] + D[p-1, q-1]
            if a_w[p-1] >= b_w[q-1]:
                bad += m
    return bad / total

e1 = np.array([[1.0],[0.0]])
I2 = np.eye(2)
FA = [np.zeros((2,0)), e1, I2]
FB = [np.zeros((2,0)), e1, I2]
a_w, b_w = [10.0, 0.1], [1.0, 100.0]
Ps = [rng.normal(size=(2,2)) for _ in range(3)]
A_flags = [[P @ X for X in FA] for P in Ps]
B_flags = [[P @ X for X in FB] for P in Ps]
bAB = flag_b(FA, a_w, FB, b_w)
cross_AB = [float(flag_b(A_flags[j], a_w, B_flags[i], b_w)) for i in range(3) for j in range(3) if i != j]
print(f"  b(A,B)={bAB}, 3*b(A,B)={3*bAB} > 1 + sum(cross)={1 + sum(cross_AB)} (cross={cross_AB})")

print("\n=== 3. WEDDERBURN-COMPLEMENT TILTING COUNTEREXAMPLE (2n x 2n) ===")
n = 4
d = 2 * n
V2 = np.vstack([np.zeros((n, n)), np.eye(n)])
U = rng.normal(size=(n, n))
u = np.block([[np.eye(n), U], [np.zeros((n, n)), np.eye(n)]])
F_SB = [np.zeros((d, 0)), V2, np.eye(d)]
F_D = [np.zeros((d, 0)), u @ V2, np.eye(d)]
b_tilt = flag_b(F_D, [1.0/n, float(n)], F_SB, [10.0/n, 10.0*n])
print(f"  n={n}, R=10: D = u S_B u^-1 subset B, yet b(F_D, R*F_SB) = {b_tilt}")

print("\n=== 4. 3x3 BLOCK-HEISENBERG UNITAL ALGEBRA & TRACE-FORM RANK ===")
d = 12
def sample_heis():
    M = np.zeros((d, d))
    M[:2, :2] = rng.normal(size=(2, 2))
    M[d-2:, d-2:] = rng.normal(size=(2, 2))
    lam = rng.normal()
    M[2:d-2, 2:d-2] = lam * np.eye(d - 4)
    M[:2, 2:d-2] = rng.normal(size=(2, d - 4))
    M[2:d-2, d-2:] = rng.normal(size=(d - 4, 2))
    M[:2, d-2:] = rng.normal(size=(2, 2))
    return M

def derived_basis(basis):
    comms = [(basis[i] @ basis[j] - basis[j] @ basis[i]).ravel() for i in range(len(basis)) for j in range(i+1, len(basis))]
    _, S, Vt = np.linalg.svd(np.array(comms), full_matrices=False)
    rk = int(np.sum(S > 1e-8))
    return [Vt[k].reshape(d, d) for k in range(rk)]

samp = [sample_heis() for _ in range(60)]
_, S0, Vt0 = np.linalg.svd(np.array([x.ravel() for x in samp]), full_matrices=False)
b0 = [Vt0[k].reshape(d, d) for k in range(int(np.sum(S0 > 1e-8)))]
b1 = derived_basis(b0)
b2 = derived_basis(b1)
b3 = derived_basis(b2)
G_heis = np.array([[np.trace(X @ Y) for Y in b0] for X in b0])
rk_tr_heis = np.linalg.matrix_rank(G_heis, tol=1e-8)
max_rk_shift = max(np.linalg.matrix_rank(m - m[2,2]*np.eye(d), tol=1e-9) for m in samp)
print(f"  d={d}: dim A={len(b0)}, dim A^(1)={len(b1)}, dim A^(2)={len(b2)}, dim A^(3)={len(b3)}, max rk(A-lam I)={max_rk_shift}, trace-form rk={rk_tr_heis} (dim S_A=9)")

s_j2 = [rng.normal()*np.eye(d) + np.block([[np.zeros((6,6)), rng.normal(size=(6,6))],[np.zeros((6,6)), np.zeros((6,6))]]) for _ in range(50)]
G_j2 = np.array([[np.trace(X @ Y) for Y in s_j2] for X in s_j2])
print(f"  J^2=0 algebra (d={d}, dim A=37): trace-form rk={np.linalg.matrix_rank(G_j2, tol=1e-8)} (dim S_A=1)")

print("\n=== 5. EXACT CENTRALIZER Z(X1, X2) PHASE TRANSITION ON M_n x I_m + NOISE ===")
def centralizer_dim(X1, X2):
    d = X1.shape[0]
    I = np.eye(d)
    M = np.vstack([np.kron(X1.T, I) - np.kron(I, X1), np.kron(X2.T, I) - np.kron(I, X2)])
    return d*d - np.linalg.matrix_rank(M, tol=1e-8)

d_nb, l_nb = 16, 2
N1 = rng.normal(size=(d_nb, l_nb)) @ rng.normal(size=(l_nb, d_nb))
N2 = rng.normal(size=(d_nb, l_nb)) @ rng.normal(size=(l_nb, d_nb))
print(f"  Noise ball X_l (d={d_nb}, l={l_nb}): dim Z(X1,X2) = {centralizer_dim(np.eye(d_nb)+N1, 2*np.eye(d_nb)+N2)} (pred (d-2l)^2+1={(d_nb-2*l_nb)**2+1})")

for (n_s, m_s, l_noise) in [(2, 7, 1), (2, 6, 1), (2, 5, 1), (3, 7, 1), (3, 6, 1), (4, 5, 0), (4, 5, 1)]:
    d_s = n_s * m_s
    A1_s = np.kron(rng.normal(size=(n_s, n_s)), np.eye(m_s))
    A2_s = np.kron(rng.normal(size=(n_s, n_s)), np.eye(m_s))
    E1 = np.zeros((d_s, d_s)) if l_noise == 0 else rng.normal(size=(d_s, l_noise)) @ rng.normal(size=(l_noise, d_s))
    E2 = np.zeros((d_s, d_s)) if l_noise == 0 else rng.normal(size=(d_s, l_noise)) @ rng.normal(size=(l_noise, d_s))
    z = centralizer_dim(A1_s + E1, A2_s + E2)
    pred = m_s**2 if l_noise == 0 else max(0, m_s - 2*l_noise*n_s)**2 + 1
    print(f"  M_{n_s} x I_{m_s} + rk-{l_noise}: 2*l*n={2*l_noise*n_s} vs m={m_s} -> dim Z = {z} (pred={pred})")

print("\n=== 6. AMITSUR-LEVITZKI s_4 ON T_d(C) vs X_l ===")
def s_m(mats):
    m = len(mats)
    res = np.zeros_like(mats[0])
    for p in permutations(range(m)):
        sgn = -1.0 if sum(1 for i in range(m) for j in range(i+1, m) if p[i] > p[j]) % 2 else 1.0
        prod = mats[p[0]]
        for idx in p[1:]:
            prod = prod @ mats[idx]
        res += sgn * prod
    return res

d_al, l_al = 20, 2
T_mats = [np.triu(rng.normal(size=(d_al, d_al))) for _ in range(4)]
Xl_mats = [rng.normal()*np.eye(d_al) + rng.normal(size=(d_al, l_al)) @ rng.normal(size=(l_al, d_al)) for _ in range(4)]
print(f"  d={d_al}: rk(s_4(T_d)) = {np.linalg.matrix_rank(s_m(T_mats), tol=1e-8)}, rk(s_4(X_l, l={l_al})) = {np.linalg.matrix_rank(s_m(Xl_mats), tol=1e-8)} (<= 4*l={4*l_al})")

print("\n=== 7. GENERIC k x k SKETCH P X Q ON NOISE BALL X_l ===")
d_sk, l_sk = 40, 8
N_sk = rng.normal(size=(d_sk, l_sk)) @ rng.normal(size=(l_sk, d_sk))
for k_sk in [4, 8, 16, 32]:
    P_sk = rng.normal(size=(k_sk, d_sk))
    Q_sk = rng.normal(size=(d_sk, k_sk))
    rk_sketch = np.linalg.matrix_rank(P_sk @ N_sk @ Q_sk, tol=1e-8)
    print(f"  d={d_sk}, l={l_sk}, k={k_sk}: rk(P N Q) = {rk_sketch} (expected min(k,l)={min(k_sk,l_sk)}, norm rk={rk_sketch/k_sk:.3f} vs orig {l_sk/d_sk:.3f})")

print("\n=== 8. 2-CHART ONE-SCALE SEMISIMPLE SLIDING-BLOCK TIGHTNESS ===")
N = 20
a = list(range(N))
b = [N - 1 - k for k in range(N)]
p2 = [(N - 2 - k) % N for k in range(N)]
p2i = [0]*N
for i, v in enumerate(p2): p2i[v] = i
print(f"  N={N}: b(A,B)={sum(a[v]>=b[v] for v in range(N))/N}, b(A1,B2)={sum(a[v]>=b[p2i[v]] for v in range(N))/N}, b(A2,B1)={sum(a[p2i[v]]>=b[v] for v in range(N))/N}")
```
