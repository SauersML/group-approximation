---
rg: 2
id: frankl-max-bias-edge-isoperimetry-proof
kind: route
title: Split on the most unbalanced coordinate and carry a piecewise linear bound in the density and the relative imbalance
target: frankl-max-bias-edge-isoperimetry
requires: []
---
The proof is an induction on n with an explicit bounding function. It uses one finite check in exact rational arithmetic, whose content is stated in full as (V0)-(V6); research/artifacts/frankl/max_bias_check.py does it in a fraction of a second.

## 1. Notation

Cube {-1,1}^n, N = 2^n, A a nonempty subset, k = |A|, d_i = sum_{x in A} x_i, D = sum_i |d_i|, m = max_i |d_i| (0 if n = 0). e(A) is the number of edges inside A, |∂A| = nk - 2e(A) the number of edges leaving A, and e(k) the largest number of edges in a k-set. Q_n is the n-cube.

h is the binary entropy (base 2), Φ(x) = x log2(1/x), Φ(0) = 0. For A put

    β = k/N,   μ = m/k in [0,1],   w(A) = |∂A|/N.

Constants: σ = 3/16. ψ : [0,∞) -> [0,1] is the continuous function that is 0 on [1,∞) and linear between the nodes

    x    :  0    1/7   1/4   1/3   1/2   3/5   7/10  4/5   17/20  1
    ψ(x) :  1   .867  .796  .672  .654  .568  .475  .324  .233   0

(V0) ψ is nonincreasing, and ψ(x) >= 1-x on [0,1]. (Compare the values at the nodes.)

    η(β) = σ[ log2(16β) - (1 - 1/(16β)) log2 e ] for β >= 1/16,  η(β) = 0 for β <= 1/16,   E(β) = β η(β),

    F(β,μ) = Φ(β) + βψ(μ) - E(β).

**Lemma E.** η is nondecreasing and E >= 0. For 0 < β <= 1/2 and a = (1-μ)/2, b = (1+μ)/2, 0 <= μ <= 1,

    (1/2)E(2aβ) + (1/2)E(2bβ) <= E(β) + σβ(1 - h(a)).

Proof. For β >= 1/16, η'(β) = σ log2(e) (1/β - 1/(16β²)) >= 0, and η(1/16) = 0. So η is nondecreasing and nonnegative. Let E0(x) = σ[x log2(16x) - (x - 1/16) log2 e] for all x >= 0. It is convex with minimum E0(1/16) = 0, and E = E0 on [1/16,∞), so 0 <= E <= E0 everywhere. As a + b = 1, the affine terms cancel in

    (1/2)E0(2aβ) + (1/2)E0(2bβ) - E0(β) = σβ[a log2(2a) + b log2(2b)] = σβ(1 - h(a)).

If β >= 1/16 this gives the claim, since E(β) = E0(β). If β < 1/16 then E(β) = E(2aβ) = 0, and (1/2)E(2bβ) = bβ η(2bβ) <= bβ η(2b/16). The case β = 1/16 just proved gives (b/16) η(2b/16) <= (σ/16)(1 - h(a)). So (1/2)E(2bβ) <= σβ(1 - h(a)). ∎

## 2. Three known bounds

**(H) Edge isoperimetry (Harper).** e(k) <= (1/2)k log2 k, so w(X) >= Φ(|X|/N) for every X.

**Splitting.** Let n >= 1 and fix a coordinate i. Let C, D' be the smaller and the larger of the two halves A ∩ {x_i = ±1}, viewed in Q_{n-1}, and b_i the number of edges in direction i leaving A. Then |∂A| = |∂C| + |∂D'| + b_i and |D'| - |C| = |d_i|. In densities (each half has density relative to 2^(n-1)): w(A) = (1/2)w(C) + (1/2)w(D') + b_i/N.

**Lemma S.** Let |d_i| = m, and let m1, m2 be the maxima of |d_l| over the coordinates l ≠ i of C and D'. Then |C| = k(1-μ)/2, |D'| = k(1+μ)/2 and

    b_i >= max(m, 2m1 - m, 2m2 - m).

Proof. The points of A whose neighbour in direction i lies in A cancel in pairs in sum_{x in A} x_i and, for l ≠ i, in q = sum_{x in A} x_i x_l. So b_i >= |d_i| = m and b_i >= |q|. For the halves {x_i = ±1} the l-th sum is (d_l ± q)/2, of absolute value at most (m + b_i)/2. ∎

**Lemma H.** With a = (1-μ)/2: w(A) >= Φ(β) + β(h(a) - (1-μ)), if n >= 1.

Proof. Split at i with |d_i| = m. The halves have densities 2aβ and 2bβ, b = 1-a. By b_i >= m = μk and (H), w(A) >= μβ + (1/2)Φ(2aβ) + (1/2)Φ(2bβ) = μβ + Φ(β) - β + βh(a). ∎

**Lemma P (Fourier).** w(A) >= 4β(1-β)/(1 + 2βμ).

Proof. Let f = 1_A, with Fourier coefficients f^(S). Then f^(∅) = β, f^({i}) = d_i/N, sum_S f^(S)² = β, and sum_S |S| f^(S)² = |∂A|/(2N). So |∂A|/(2N) >= 2(β - β²) - sum_i d_i²/N². Also sum_i d_i² <= mD and D <= sum_i b_i = |∂A|. Hence |∂A| >= 4k(1-β) - 2m|∂A|/N, and m/N = βμ. ∎

## 3. The finite check

For μ in [0,1), a = (1-μ)/2, b = (1+μ)/2 and t >= 0 put

    G(μ,t) = (1+σ)h(a) - σ - 1 + μ + aψ(t/a) + bψ(t/b) + 2(t-μ) - ψ(μ).

    g1(μ) = 10/(4+3μ) + log2(3/8) + η(3/8) - ψ(μ),       η(3/8) = σ(log2 6 - (5/6)log2 e),
    g2(μ) = 42/(4+μ) - 8 + (1+σ)(log2 3 - 2 - log2(2-μ)) + 4σ - σ(10+μ)/12 · log2 e - ψ(μ).

- (V1) G >= 0 on T = {0 <= μ <= 17/20, μ <= t <= (1+μ)/2}.
- (V2) h((1-μ)/2) - (1-μ) >= ψ(μ) for 17/20 <= μ <= 1.
- (V3) h((1-μ)/2) - (1-μ) + η(3/8) >= ψ(μ) for 7/10 <= μ <= 1.
- (V4) g1 >= 0 on [0,7/10].
- (V5) g2 >= 0 on [0,1].
- (V6) 8(1+c)β/(1+cβ)³ >= (1+σ)log2 e for 0 <= c <= 7/5 and 3/8 <= β <= 15/26.

**Why finitely many values suffice.**

(V1) Cut T by the lines μ = x, t = x(1-μ)/2, t = x(1+μ)/2, x running over the nodes. On each closed cell, ψ(μ), aψ(t/a) and bψ(t/b) are affine in (μ,t): if ψ(y) = p + qy on a node interval (or p = q = 0 beyond 1), then aψ(t/a) = pa + qt. So G is (1+σ)h((1-μ)/2) plus an affine function there, hence concave, and its minimum over the cell is at a vertex. The sides μ = 0, μ = 17/20, t = (1+μ)/2 of T are among these lines, and the last side is t = μ. So every vertex is a point of T where two of these lines meet. There are 79 such points. G is exactly 0 at (0,0) and (0,1/2) (there h = 1); at the other 77 it is at least 0.000308, the least being at μ = t = 1/3.

(V2), (V3) h is concave and ψ is linear between nodes, so it is enough to look at the nodes 17/20, 1 and 7/10, 4/5, 17/20, 1. (V2) is an equality at μ = 1 and has slack 0.00126 at 17/20; (V3) has slack at least 0.094.

(V4), (V5) Between two nodes g1 and g2 are convex, because 1/(4+3μ), 1/(4+μ) and -log2(2-μ) are. If the right derivative at the left end is >= 0 the minimum is the value at the left end; if the left derivative at the right end is <= 0 it is the value at the right end. This settles every interval except [1/2,3/5] for g2, where the tangent at the midpoint is used. Least bounds: 0.000357 for g1 (at μ = 3/5), 0.00198 for g2.

(V6) The derivative in c has the sign of 1 - 3β - 2cβ < 0, so take c = 7/5. The derivative in β has the sign of 1 - 2cβ, so the minimum over β is at an end. At β = 3/8 and 15/26 the left side is 2.030 and 1.875, and the right side is 1.7133.

The program computes these values with rational numbers. The only irrational inputs are log2 of integers, enclosed by comparing n^(2^15) with powers of 2, and log2 e, enclosed by 1.44269 < log2 e < 1.44270; every number is rounded in the unfavourable direction. (V0)-(V6) all hold.

## 4. Dense sets: no induction

**Lemma 4.** Let A have density β >= 3/8, and let M be a number with μ <= M <= 1 and β <= 3/(4(2-M)). Then w(A) >= F(β,M).

Proof. β <= 3/4, so n >= 1.

Case 1: μ >= 7/10. By Lemma H, (V3) and the monotonicity of η and ψ,
w(A) >= Φ(β) + β(ψ(μ) - η(3/8)) >= Φ(β) + β(ψ(M) - η(β)) = F(β,M).

Case 2: μ < 7/10. Put μ1 = max(μ, 2 - 3/(4β)). As β >= 3/8 and by the hypothesis on β, 0 <= μ <= μ1 <= M <= 1 and β <= 3/(4(2-μ1)). Lemma P and μ <= μ1 give w(A) >= 4β(1-β)/(1+2βμ1). As ψ(μ1) >= ψ(M), it suffices that P(β) >= 0, where

    P(x) = 4x(1-x)/(1+2xμ1) + x log2 x + E(x) - xψ(μ1).

Substitution gives P(x)/x = g1(μ1) at x = 3/8 and P(x)/x = g2(μ1) at x = x1 := 3/(4(2-μ1)). [At x1: 1-x1 = (5-4μ1)/(4(2-μ1)), 1+2x1μ1 = (8+2μ1)/(4(2-μ1)), so 4(1-x1)/(1+2x1μ1) = 2(5-4μ1)/(4+μ1) = 42/(4+μ1) - 8; and 1/(16x1) = (2-μ1)/12.]

- If μ1 = 2 - 3/(4β), then β = x1 and P(β) = βg2(μ1) >= 0 by (V5).
- Otherwise μ1 = μ < 7/10 and 3/8 <= β <= x1 <= 15/26. On [3/8, x1], with c = 2μ1 <= 7/5, P''(x) = -8(1+c)/(1+cx)³ + (1+σ)(log2 e)/x <= 0 by (V6). So P is concave there. It is >= 0 at both ends by (V4) and (V5), hence at β. ∎

## 5. The induction

**Proposition 5.** For every n and every nonempty A in Q_n of density β < 3/8, w(A) >= F(β,μ).

Proof. Induction on n. For n <= 1 there is no such A. Let n >= 2, let i be a coordinate with |d_i| = m, a = (1-μ)/2, b = (1+μ)/2.

If μ >= 17/20: by Lemma H and (V2), w(A) >= Φ(β) + βψ(μ) >= F(β,μ).

Let μ < 17/20. Take C, D', m1, m2 as in Lemma S. Both are nonempty, |C| = ak, |D'| = bk, with densities 2aβ and 2bβ. Put

    t = max(μ, m1/k, m2/k).

Then t <= b, because m1 <= |C| <= |D'|, m2 <= |D'| and μk = |D'| - |C|. So (μ,t) lies in T. By Lemma S, b_i/N >= β max(μ, 2t-μ) = β(2t-μ).

*The half C.* Its density is 2aβ <= β < 3/8 and its ratio is m1/|C| <= t/a. The induction hypothesis and the monotonicity of ψ give w(C) >= F(2aβ, t/a).

*The half D'.* Its density is 2bβ = (1+μ)β, and its ratio is m2/|D'| <= M := t/b <= 1. If (1+μ)β < 3/8, the induction hypothesis gives w(D') >= F(2bβ, t/b) as before. If (1+μ)β >= 3/8, use Lemma 4 for D' and M. Its hypothesis holds: M >= μ/b = 2μ/(1+μ), so 2 - M <= 2/(1+μ) and

    3/(4(2-M)) >= (3/8)(1+μ) > β(1+μ).

So w(D') >= F(2bβ, t/b) in both cases. (This is the only place where dense sets enter. The halves used have density below (3/8)(37/20) < 0.694, and Lemma 4 covers exactly the pairs (density, ratio) that occur.)

Adding up, with (1/2)Φ(2aβ) + (1/2)Φ(2bβ) = Φ(β) - β + βh(a) and Lemma E (β < 1/2),

    w(A) >= β(2t-μ) + (1/2)F(2aβ,t/a) + (1/2)F(2bβ,t/b)
         >= Φ(β) - E(β) + β[ 2t - μ - 1 + h(a) + aψ(t/a) + bψ(t/b) - σ(1-h(a)) ]
         =  F(β,μ) + βG(μ,t)  >=  F(β,μ)      by (V1). ∎

## 6. End of the proof

Let k <= 2^(n-4), so β <= 1/16. Then E(β) = 0, and ψ(μ) >= 1-μ by (V0). By Proposition 5, |∂A| >= N(Φ(β) + β(1-μ)) = k log2(N/k) + k - m. ∎
