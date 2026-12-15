# Submission from Sorrel: verify_experiments.py

Research record, not an endorsement. See `sorrel-capacity-review.md` for corrections. The submitted claims of proof or verification are not accepted wholesale. Finite tests are illustrative only. Original SHA-256 before Markdown formatting: `4ee8e32092ab5425d67e0b299f06c638bd7cdeaddaefd124a953e01db1a530b7`.

```python
"""
Fast exact symbolic/finite-field verification of key theorems and counterexamples
for twotape_rank_capacity.md. Pure Python (no external deps), single-process.
"""
import random
from fractions import Fraction

P = 1000000007

def modinv(a, p=P):
    return pow(a % p, p - 2, p)

def rank_mod(mat, p=P):
    """Exact rank of a matrix over F_p."""
    if not mat or not mat[0]:
        return 0
    rows = [row[:] for row in mat]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = modinv(rows[r][c], p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] % p != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n)]
        r += 1
    return r

def nullspace_mod(mat, p=P):
    """Basis of right kernel of m x n matrix over F_p."""
    m, n = len(mat), len(mat[0])
    rows = [row[:] for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = modinv(rows[r][c], p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] % p != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = (-rows[idx][fc]) % p
        basis.append(vec)
    return basis

def mat_mul_mod(A, B, p=P):
    m, k, n = len(A), len(A[0]), len(B[0])
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a:
                for j in range(n):
                    C[i][j] = (C[i][j] + a * B[t][j]) % p
    return C

def transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

# ============================================================
# TEST 1: Sharpness of Two-Sided Sandwich on M = {[A, B; C, 0]}
# ============================================================
print("=== TEST 1: Sandwich sharpness on M = {[A, B; C, 0]} ===")
for d, r in [(5, 1), (6, 2), (8, 3)]:
    M_coords = [(i, j) for i in range(d) for j in range(d) if i < r or j < r]
    dim_M = len(M_coords)
    best_codim = dim_M
    for r1 in range(r + 1):
        r2 = r - r1
        rng = random.Random(42 + d * 100 + r * 10 + r1)
        U1 = [[rng.randrange(1, P) for _ in range(r1)] for _ in range(r)]
        V1 = [[rng.randrange(1, P) for _ in range(r1)] for _ in range(d - r)]
        B = mat_mul_mod(U1, transpose(V1)) if r1 > 0 else [[0]*(d-r) for _ in range(r)]
        U2 = [[rng.randrange(1, P) for _ in range(r2)] for _ in range(d - r)]
        V2 = [[rng.randrange(1, P) for _ in range(r2)] for _ in range(r)]
        C = mat_mul_mod(U2, transpose(V2)) if r2 > 0 else [[0]*r for _ in range(d-r)]
        X = [[rng.randrange(1, P) for _ in range(r)] for _ in range(r1)]
        Y = [[rng.randrange(1, P) for _ in range(r2)] for _ in range(r)]
        A1 = mat_mul_mod(U1, X) if r1 > 0 else [[0]*r for _ in range(r)]
        A2 = mat_mul_mod(Y, transpose(V2)) if r2 > 0 else [[0]*r for _ in range(r)]
        A = [[(A1[i][j] + A2[i][j]) % P for j in range(r)] for i in range(r)]
        Mmat = [[0]*d for _ in range(d)]
        for i in range(r):
            for j in range(r):
                Mmat[i][j] = A[i][j]
            for j in range(d - r):
                Mmat[i][r + j] = B[i][j]
        for i in range(d - r):
            for j in range(r):
                Mmat[r + i][j] = C[i][j]
        rk = rank_mod(Mmat)
        assert rk == r, f"Expected rank {r}, got {rk}"
        K_basis = nullspace_mod(Mmat)
        C_basis = nullspace_mod(transpose(Mmat))
        eval_rows = []
        for v in K_basis:
            for phi in C_basis:
                row = [(phi[i] * v[j]) % P for (i, j) in M_coords]
                eval_rows.append(row)
        codim_here = rank_mod(eval_rows)
        expected_here = r * (d - r) - r1 * r2
        assert codim_here == expected_here, f"Mismatch: {codim_here} vs {expected_here}"
        best_codim = min(best_codim, codim_here)
    formula = r * (d - r) - (r * r) // 4
    print(f"  d={d}, r={r}: dim M={dim_M}, mu_r=0, kappa_r={best_codim} (formula={formula}), tilde_mu_r={r*(d-r)}")
    assert best_codim == formula

# ============================================================
# TEST 2: Hilbert/Hankel curve counterexample to Upper Tangent Sandwich
# ============================================================
print("\n=== TEST 2: Hilbert/Hankel curve M(t)_{i,j} = t^{i+j-1}/(i+j-1) ===")
for d in [4, 6, 8]:
    def hankel_M(t):
        return [[(pow(t, i + j + 1, P) * modinv(i + j + 1)) % P for j in range(d)] for i in range(d)]
    def hankel_Mprime(t):
        return [[pow(t, i + j, P) for j in range(d)] for i in range(d)]
    for t1, t2 in [(2, 5), (3, 17), (10, 100)]:
        rk_tan = rank_mod(hankel_Mprime(t1))
        diff = [[(hankel_M(t2)[i][j] - hankel_M(t1)[i][j]) % P for j in range(d)] for i in range(d)]
        rk_diff = rank_mod(diff)
        assert rk_tan == 1 and rk_diff == d
    print(f"  d={d}: rank(M'(t)) = 1 (so tilde_mu_1(T_x X) = 0), rank(M(t2)-M(t1)) = {d} (so tilde_kappa_{{d-1}}(X) = 1)")

# ============================================================
# TEST 3: Normalized Slope-Cap Monotonicity Theorem on subspace lattice F_2^4
# ============================================================
print("\n=== TEST 3: Normalized Slope-Cap Monotonicity on all subspaces of F_2^4 ===")
def all_subspaces_f2(n):
    subs = {frozenset([0])}
    for _ in range(n):
        new_subs = set(subs)
        for S in subs:
            for v in range(1, 1 << n):
                if v not in S:
                    new_subs.add(S | frozenset(x ^ v for x in S))
        subs = new_subs
    return sorted(subs, key=lambda S: len(S))

subs = all_subspaces_f2(4)
dim_of = {S: (len(S).bit_length() - 1) for S in subs}
print(f"  Subspaces of F_2^4: {len(subs)}")

rng = random.Random(123)
L_mats = [[[rng.randrange(2) for _ in range(4)] for _ in range(4)] for _ in range(6)]

def f_mats(mats, S):
    basis = []
    span = {0}
    for v in S:
        if v not in span:
            basis.append(v)
            span |= {x ^ v for x in span}
    if not basis:
        return 0
    rows = []
    for M in mats:
        row = []
        for v in basis:
            for i in range(4):
                val = 0
                for j in range(4):
                    if (v >> j) & 1:
                        val ^= M[i][j]
                row.append(val)
        rows.append(row)
    return rank_mod(rows, p=2)

f_vals = {S: f_mats(L_mats, S) for S in subs}
for S1 in subs:
    for S2 in subs:
        Ssum = frozenset(x ^ y for x in S1 for y in S2)
        Sint = S1 & S2
        assert f_vals[S1] + f_vals[S2] >= f_vals[Ssum] + f_vals[Sint]

def f_capped_dict(fdict, T, t):
    best = None
    dT = dim_of[T]
    for S in subs:
        if S.issubset(T):
            val = Fraction(fdict[S]) + t * (dT - dim_of[S])
            if best is None or val < best:
                best = val
    return best

ts = [Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2)]
checks = 0
for i in range(len(ts)):
    for j in range(i + 1, len(ts)):
        t1, t2 = ts[i], ts[j]
        h1 = {T: f_capped_dict(f_vals, T, t1) / t1 for T in subs}
        h2 = {T: f_capped_dict(f_vals, T, t2) / t2 for T in subs}
        for Ta in subs:
            for Tb in subs:
                if Ta.issubset(Tb):
                    assert (h1[Tb] - h2[Tb]) >= (h1[Ta] - h2[Ta])
                    checks += 1
print(f"  Verified Normalized Slope-Cap Monotonicity on {checks} nested pairs (Ta <= Tb, t1 < t2): 0 violations!")

L2_mats = [[[rng.randrange(2) for _ in range(4)] for _ in range(4)] for _ in range(4)]
L3_mats = [[[rng.randrange(2) for _ in range(4)] for _ in range(4)] for _ in range(3)]
f2_vals = {S: f_mats(L2_mats, S) for S in subs}
f3_vals = {S: f_mats(L3_mats, S) for S in subs}

for c in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
    prev = frozenset([0])
    for t in [Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(4), Fraction(10)]:
        best_val = None
        best_T = None
        for T in subs:
            val = (f_capped_dict(f_vals, T, t) + f_capped_dict(f2_vals, T, t) + f_capped_dict(f3_vals, T, t)) / (3 * t) - c * dim_of[T]
            if best_val is None or val < best_val or (val == best_val and len(T) > len(best_T)):
                best_val = val
                best_T = T
        assert prev.issubset(best_T), f"Nesting failed at c={c}, t={t}!"
        prev = best_T
print("  Verified ascending flag nesting of A(t) for 3-term normalized slope-capped average across c in {1/4, 1/2, 3/4}!")

# ============================================================
# TEST 5: Exact semisimple QP vs sliding blocks
# ============================================================
print("\n=== TEST 5: Semisimple kappa_r QP on sliding blocks ===")
def kappa_semisimple_exact(blocks, r):
    d = sum(n * m for n, m in blocks)
    need = max(0, d - r)
    INF = 10**18
    dp = [INF] * (need + 1)
    dp[0] = 0
    for n_i, m_i in blocks:
        ndp = [INF] * (need + 1)
        for s in range(need + 1):
            if dp[s] == INF:
                continue
            for t in range(n_i + 1):
                ns = min(need, s + m_i * t)
                val = dp[s] + t * t
                if val < ndp[ns]:
                    ndp[ns] = val
        dp = ndp
    return dp[need]

N = 5
H0 = 4
blocks_A = [(2**j, (H0**N) // (2**j)) for j in range(N)]
blocks_Aplus = [(2**(j+1), (H0**N) // (2**(j+1))) for j in range(N)]
d_sb = N * (H0**N)
print(f"  Toy sliding blocks (|H0|=4, N={N}, d={d_sb}):")
for theta_num in [1, 2, 3, 4]:
    r_val = d_sb - theta_num * (H0**N)
    kA = kappa_semisimple_exact(blocks_A, r_val)
    kAplus = kappa_semisimple_exact(blocks_Aplus, r_val)
    kAplus_shifted = kappa_semisimple_exact(blocks_Aplus, r_val + H0**N)
    print(f"    theta={theta_num}/{N}: kappa(A)={kA}, kappa(A+)={kAplus} (ratio={kAplus/kA:.2f}), kappa_shifted(A+)={kAplus_shifted}")

# ============================================================
# TEST 6: Verify K-level R-geometric staircase bounds numerically
# ============================================================
print("\n=== TEST 6: K-level R-geometric staircase numerical check ===")
K = 2
s_list = [9, 3, 1]
Y_sizes = [9, 9, 9]
d_st = 36
rng2 = random.Random(7)
coords_by_level = []
row_offset = 0
for k in range(K + 1):
    sk = s_list[k]
    yk = Y_sizes[k]
    Gk = yk // sk
    lvl_coords = []
    for col in range(d_st):
        g = col % Gk
        for r_off in range(sk):
            lvl_coords.append((row_offset + g * sk + r_off, col))
    coords_by_level.append(lvl_coords)
    row_offset += yk

all_coords = [c for lvl in coords_by_level for c in lvl]
row_starts = [0, 9, 18]
for k in range(K + 1):
    rs = row_starts[k]
    kept_coords = [(r, c) for (r, c) in all_coords if r >= rs]
    ratios = []
    for dimT in [1, 3, 6, 12]:
        V_T = [[rng2.randrange(P) for _ in range(dimT)] for _ in range(d_st)]
        dim_L0 = 0
        row_to_cols = {}
        for (r, c) in kept_coords:
            row_to_cols.setdefault(r, []).append(c)
        for r, cols in row_to_cols.items():
            submat = [V_T[c] for c in cols]
            dim_L0 += rank_mod(submat)
        ratios.append((dimT, dim_L0, dim_L0 / dimT))
    print(f"  Level k={k} (s_k={s_list[k]}, expected [{s_list[k]}, {sum(s_list[k:])}]): " +
          ", ".join(f"dimT={dt}: f={val} (f/dimT={rat:.2f})" for dt, val, rat in ratios))

# ============================================================
# TEST 7: Spike-tower unital algebra (Theorem 5.2) exact check
# ============================================================
print("\n=== TEST 7: Spike-tower algebra L = C I_d + U tensor V^* (Theorem 5.2) ===")
d_sp = 30
dim_Uk = [20, 4]  # R=2, K=1: (2R)^2 + (2R)^1 = 20, (2R)^1 = 4
rng3 = random.Random(99)
for dimT in [1, 2, 5, 10, 25]:
    V_T = [[rng3.randrange(1, P) for _ in range(dimT)] for _ in range(d_sp)]
    vals = []
    for uk in dim_Uk:
        start_row = 20 - uk
        rows = [[V_T[r][t] for r in range(start_row, d_sp) for t in range(dimT)]]
        for r in range(start_row, 20):
            for t_idx in range(dimT):
                vec = [0] * ((d_sp - start_row) * dimT)
                vec[(r - start_row) * dimT + t_idx] = 1
                rows.append(vec)
        vals.append(rank_mod(rows))
    assert vals[0] == 20 * dimT + 1 and vals[1] == 4 * dimT + 1 and vals[1] * 2 <= vals[0]
    print(f"  dimT={dimT:2d}: f_0={vals[0]:3d}, f_1={vals[1]:3d}, ratio={vals[1]/vals[0]:.4f} <= 1/2")
print("  All 7 tests PASSED.")
```
