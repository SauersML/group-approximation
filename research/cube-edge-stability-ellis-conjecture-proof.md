---
rg: 2
id: cube-edge-stability-ellis-conjecture-proof
kind: route
title: Pass to the fuller half-cube again and again; the number of points lost can never lie between an eighth and a third of the set
target: cube-edge-stability-ellis-conjecture
requires: [frankl-max-bias-bound-below-three-eighths]
---
**Idea.** Cut the cube along the coordinate in which A is most unbalanced, keep the fuller half, and repeat until a subcube of dimension r is left. Let X be the number of points lost so far. Counting edges shows that X can never lie in [k/8, k/3] (Step 1). If one cut made X jump over this gap, the set would be nearly balanced in every coordinate, and then its boundary would be too large (Step 2). So X stays below k/8.

## 1. Notation and four facts

k = 2^r. e(X) is the largest number of edges inside an X-set of vertices of a cube; it is attained by the initial segment {0, ..., X-1} in binary order (Harper), and e(k) = rk/2. For a set B in a cube, e(B) is the number of edges inside B. Put λ = e(k) - e(A). As |∂A| = nk - 2e(A), we have |∂A| = k(n-r) + 2λ, that is ε = 2λ/k. The hypothesis is λ < k/4.

For integers 0 <= X <= k let p_r(X) = rX - 2e(X). This is the edge boundary of an initial segment inside the r-cube.

- (F1) p_r(X) >= X log2(k/X) (Harper).
- (F2) p_r(k-X) = p_r(X), because the complement of an initial segment in the r-cube is a copy of an initial segment. Hence e(k-X) = e(k) - rX + e(X).
- (F3) e(a) + e(b) <= e(a+b) (disjoint unions).
- (F4) p_r(X) >= 2X for 0 <= X <= k/3.

Proof of (F4), by induction on r. If X <= k/4, use (F1). Let k/4 < X <= k/3; then r >= 2. Put Y = k/2 - X and Z = X - k/4. As X <= k/2, p_r(X) = X + p_{r-1}(X) = X + p_{r-1}(Y) by (F2). As Y < k/4, p_{r-1}(Y) = Y + p_{r-2}(Y) = Y + p_{r-2}(Z) by (F2). Finally 0 < Z <= k/12 = 2^(r-2)/3, so p_{r-2}(Z) >= 2Z by induction. Together p_r(X) >= X + Y + 2Z = 2X. ∎

## 2. The chain

Let A_0 = A, a subset of the n-cube. Suppose A_j is a nonempty subset of a cube of dimension r + u with u >= 1. Choose a coordinate i of this cube for which the numbers of points of A_j on the two sides differ most. Let A_{j+1} be the part of A_j on the fuller side and C_{j+1} the part on the other side. Then A_{j+1} lies in a cube of dimension r + u - 1. After n - r steps we reach a subcube S of dimension r. Put X_j = |A∖A_j| = |C_1| + ... + |C_j|.

**Lemma 1.** Let X = X_j, and let A_j lie in the subcube Q of dimension r + u. Then

    (a)  λ >= p_r(X) - X,
    (b)  the edge boundary of A_j inside Q is at most uk + 2λ + (2-u)X - p_r(X).

Proof. A_{i-1} is the disjoint union of A_i and C_i, and the edges between these two sets all have the direction of step i, so there are at most |C_i| of them. So e(A) <= e(A_j) + sum_{i<=j} (e(C_i) + |C_i|) <= e(A_j) + e(X) + X by (F3). As e(A_j) <= e(k-X), (F2) gives e(A) <= e(k) - rX + 2e(X) + X, which is (a). The boundary in (b) is (r+u)(k-X) - 2e(A_j) <= (r+u)(k-X) - 2e(A) + 2e(X) + 2X, and 2e(A) = rk - 2λ. ∎

## 3. Step 1: the gap

**Lemma 2.** X_j does not lie in [k/8, k/3], for any j.

Proof. Let X = X_j. If k/8 <= X <= k/4, then by (a) and (F1) λ >= X log2(k/(2X)). The function x log2(1/(2x)) is concave and equals 1/4 at x = 1/8 and at x = 1/4. So λ >= k/4, a contradiction. If k/4 <= X <= k/3, then λ >= 2X - X >= k/4 by (a) and (F4), a contradiction again. ∎

## 4. Step 2: no jump over the gap

**Lemma 3.** If X_j < k/8 then X_{j+1} < k/8.

Proof. Suppose not. By Lemma 2, X_{j+1} > k/3. Write X_j = xk, 0 <= x < 1/8, b = |A_j| = (1-x)k, and let A_j lie in the cube Q of dimension r + u, u >= 1. Let m be the largest difference between the numbers of points of A_j on the two sides of a coordinate of Q. The smaller side has X_{j+1} - X_j points, so

    m = b - 2(X_{j+1} - X_j) = k + X_j - 2X_{j+1} < (1/3 + x)k.                (1)

Let w be the edge boundary of A_j inside Q. By (b), λ < k/4, and p_r(X_j) >= 3X_j (from (F1), as X_j < k/8),

    w < k[ u + 1/2 + (2-u)x - 3x ].                                            (2)

*u = 1 and u = 2.* We use the bound

    w >= 4b(1 - b/N)/(1 + 2m/N),   N = 2^(r+u).                                (3)

(Fourier analysis. Let g be the indicator function of A_j, d_i the signed difference in coordinate i, b_i the number of boundary edges in direction i. Then g^(∅) = b/N, g^({i}) = ± d_i/N, sum_T g^(T)² = b/N and sum_T |T| g^(T)² = w/(2N). So w/(2N) >= 2(b/N - b²/N²) - sum_i d_i²/N². Points of A_j whose neighbour in direction i is in A_j cancel in d_i, so |d_i| <= b_i and sum_i d_i² <= m sum_i b_i = mw. This gives w >= 4b(1 - b/N) - 2mw/N.)

For u = 1, N = 2k, and (1), (3) give w > 2k(1-x²)/(4/3 + x), while (2) says w < k(3/2 - 2x). But (3/2 - 2x)(4/3 + x) = 2 - (7/6)x - 2x² <= 2(1-x²). Contradiction.

For u = 2, N = 4k, and (1), (3) give w > k(1-x)(3+x)/(7/6 + x/2), while (2) says w < k(5/2 - 3x). But (5/2 - 3x)(7/6 + x/2) = 35/12 - (9/4)x - (3/2)x² <= 3 - 2x - x² = (1-x)(3+x). Contradiction.

*u >= 3.* The density b/N of A_j in Q is at most 1/8, and by (1) its relative imbalance is

    m/b < (1/3 + x)/(1-x) <= (11/24)/(7/8) = 11/21.

By frankl-max-bias-bound-below-three-eighths, w >= b log2(N/b) + c b with c = ψ(11/21) - η(1/8), because ψ is nonincreasing and η is nondecreasing. Here ψ(11/21) > 0.633 (ψ is linear from 0.654 at 1/2 to 0.568 at 3/5) and η(1/8) = (3/16)(1 - (1/2)log2 e) < 0.053. So c > 1/2. As log2(N/b) >= u,

    w >= (1-x)k(u + 1/2) = k[ u + 1/2 - ux - x/2 ].

By (2), w < k[ u + 1/2 - ux - x ]. Contradiction. ∎

## 5. End of the proof

X_0 = 0, so by Lemma 3 all X_j are smaller than k/8. For the last one, X = |A∖S| < k/8. As |S| = |A|, δ = |A Δ S|/|A| = 2X/k < 1/4. By (a) and (F1), λ >= X log2(k/(2X)) = (k/2) δ log2(1/δ), so ε = 2λ/k >= δ log2(1/δ) (trivially if X = 0). This proves the theorem.

## 6. The corollary

*Lower bounds.* Let |A Δ C| >= δ|A| for every subcube C, with δ >= 1/4. Then ε >= 1/2 by the theorem. Let δ <= 1/4. If ε >= 1/2, then ε >= δ log2(1/δ), because x log2(1/x) increases on (0, 1/e) and is 1/2 at 1/4. If ε < 1/2, the theorem gives S with δ <= δ' = |A Δ S|/|A| < 1/4 and ε >= δ' log2(1/δ') >= δ log2(1/δ). For δ = 2^(-j) these bounds are j 2^(-j) for every j >= 1.

*Examples (Ellis).* Let j >= 1, r >= j+1, n >= r+1. Let S be an r-dimensional subcube, P and P'' two disjoint subcubes of S of dimension r-j-1, P' the translate of P'' in a direction not in S, and A = (S∖P) ∪ P'. Removing P from S destroys e(P) + (j+1)|P| edges, and adding P' creates e(P) + |P|. So λ = j|P| = j 2^(-j-1) k and ε = j 2^(-j). Every subcube C has |A Δ C| >= 2^(-j) k:
- C = S: |A Δ S| = 2|P| = 2^(-j)k.
- dim C >= r+1: at least |C| - k >= k points of C are outside A.
- dim C <= r-1: at least k/2 points of A are outside C.
- dim C = r, C ≠ S: |C ∩ S| <= k/2, so |A ∩ C| <= k/2 + |P'| and |A Δ C| >= 2(k/2 - 2^(-j-1)k) = (1 - 2^(-j))k >= 2^(-j)k.

So f(2^(-j)) <= j 2^(-j). The function f is nondecreasing, because a larger δ leaves fewer sets A. So f(δ) <= f(1/2) <= 1/2 for δ <= 1/2. ∎
