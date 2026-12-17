---
rg: 2
id: exact-test-for-invariant-matchings-in-the-plane-proof
kind: route
title: "Repair the matching at the scales 2^(2^k), each time with the flow of least energy on a grid"
target: exact-test-for-invariant-matchings-in-the-plane
requires: []
---

`C`, `c` are positive constants that may change from line to line. A *charge* is a number of red points minus a number of blue points.

## 1. The lower bound

*Source.* M. Huesmann, F. Mattesini and F. Otto, [arXiv:2109.13590](https://arxiv.org/abs/2109.13590), formula (2.49), which is Step 1 in the proof of their Lemma 2.5 (the lemma itself is an almost sure statement): for all large powers of two `L`,

    E sup { sum over x in R of ζ(x) - sum over y in B of ζ(y) }  >=  c L^2 sqrt(log L),        (1)

where the supremum is over the functions `ζ` that vanish outside `(0,L)^2`, have mean 0, and satisfy `|∇ζ| <= 1`.

Let `M` be an invariant matching and `ζ` such a function. A point of the square has distance at most `L/2` from its boundary, so `|ζ| <= L/2`, and `|ζ(x) - ζ(y)| <= min(|x - y|, L)`. The difference in (1) is the sum of `ζ(x) - ζ(M(x))` over all red `x` such that `x` or `M(x)` lies in the square. So it is at most

    sum over red x in the square of min(|x - M(x)|, L)  +  sum over blue y in the square of min(|y - M^(-1)(y)|, L).

This bound does not depend on `ζ`. Its mean is `2 L^2 E min(X, L)`: for the blue points the typical distance has the same law, since for each `t` the red and the blue points with distance larger than `t` to their partners have the same intensity. (Sum over `z` in `Z^2` the mean number of pairs with `x` in `[0,1)^2` and `M(x)` in `z + [0,1)^2`, and use the invariance.) So `E min(X, L) >= (c/2) sqrt(log L)`. For general `m` take the largest power of two `L <= m`. This is part 1 of Theorem 1.

## 2. A flow on a grid

**Lemma.** *Let `N >= 2`, let `V` be the grid `{0, ..., N-1}^2`, in which neighbours are joined by edges, and let `q_v`, `v` in `V`, be independent random variables with mean 0 and variance `σ^2`. Let `q'` be their average. There is a flow `h` on the edges with divergence `q_v - q'` at each `v`, and*

    E sum over the edges of |h|  <=  C σ N^2 sqrt(log N).

*Proof.* The functions `cos(π ξ_1 (v_1 + 1/2)/N) cos(π ξ_2 (v_2 + 1/2)/N)`, `ξ` in `V`, are orthogonal eigenfunctions of the Laplace operator of the grid, with eigenvalues

    λ_ξ = 4 sin^2(π ξ_1/2N) + 4 sin^2(π ξ_2/2N)  >=  4 |ξ|^2/N^2,

since `sin(πs/2) >= s` for `0 <= s <= 1`. Let `u_ξ` be the normalized functions, and let `a_ξ` be the coefficient of `q` at `u_ξ`. For `ξ != 0` the function `u = sum over ξ != 0 of a_ξ u_ξ/λ_ξ` has Laplacian `q - q'`, and its gradient `h` is a flow with this divergence. The sum of `|h|^2` over the edges is the sum of `a_ξ^2/λ_ξ`. As the `q_v` are independent, `E a_ξ^2 = σ^2`. So

    E sum of |h|^2  <=  σ^2 (N^2/4) · sum over ξ != 0 in V of 1/|ξ|^2  <=  C σ^2 N^2 log N.

There are at most `2N^2` edges. Use the inequality of Cauchy and Schwarz. ∎

## 3. The matching

The scheme of nested squares is that of A. Holroyd, R. Pemantle, Y. Peres and O. Schramm, [arXiv:0712.1867](https://arxiv.org/abs/0712.1867), proof of Theorem 1 (ii) in Section 3, with squares of side `2^k`. Here the scales are `2^(2^k)`, and inside a square the matching comes from the Lemma.

Let `L_k = 2^(2^k)` for `k >= 0`. So `L_0 = 2` and `L_(k+1) = L_k^2`. Choose random grids of squares of side `L_k` in the plane, `k >= 0`, such that every square of side `L_(k+1)` is a union of squares of side `L_k`, with a joint law that is invariant under translations, and independent of `R` and `B`. (The corners are given by a uniformly distributed element of the inverse limit of the groups `R^2/L_k Z^2`.)

*Stage 0.* In each square of side `L_0` match as many red with blue points as possible, by a fixed measurable rule that depends only on the points and the smaller grids in the square, seen from its corner. All later choices are made by such rules as well.

After stage `k` the following will hold: *all matched pairs lie in one square of side `L_k`; and in each square `v` of side `L_k` the points that are not matched have only one colour.* So their number is `|Δ(v)|`, where `Δ(v)` is the charge of all points in `v`.

*Stage `k+1`.* Let `Q` be a square of side `L_(k+1)`. It consists of `N^2` squares `v` of side `L_k`, with `N = L_(k+1)/L_k = L_k >= 2`, in the form of a grid `V`. Given the grids, the charges `Δ(v)` are independent, with mean 0 and variance `2 L_k^2`. Let `D` be their sum, the charge of `Q`. Let `D >= 0`; otherwise exchange the colours. Choose integers `0 <= r_v <= max(Δ(v), 0)` with sum `D`. In each `v` with `Δ(v) > 0` leave `r_v` of the red points as they are. The other unmatched red points of `Q` are as many as the unmatched blue points. Match them such that the sum of the grid distances `|v - v'|_1` between the squares of partners is as small as possible.

This keeps the two properties. We estimate the lengths. The least sum of grid distances is the same if one may divide points (the extreme points of the set of doubly stochastic matrices are permutations), and it is the least sum of `|h|` over all real flows `h` on the grid with divergence `Δ(v) - r_v`, since a flow can be cut into paths and cycles. One such flow is `h_1 + h_2`, where `h_1` is the flow of the Lemma with divergence `Δ(v) - D/N^2`, and `h_2` moves the total mass `D`, equally distributed, to the distribution `r_v`, by paths of length at most `2N`. We have `E |D| <= (2 L_(k+1)^2)^(1/2) <= 2 N L_k`. So the least sum has a mean of at most

    C L_k N^2 sqrt(log N) + 2N · 2N L_k  <=  C L_k N^2 sqrt(log L_k).

Two partners `x` in `v` and `y` in `v'` have `v != v'`, since in one `v` only one colour is left. So `|x - y| <= L_k (|v - v'|_1 + 2) <= 3 L_k |v - v'|_1`. With `N L_k = L_(k+1)` we get:

**(2)** *the sum of the lengths of the pairs that are made at stage `k+1` in `Q` has a mean of at most `C sqrt(log L_k)` times the area of `Q`.*

Their number is at most the sum of all `|Δ(v)|`, so:

**(3)** *the number of these pairs has a mean of at most `2/L_k` times the area of `Q`.*

By the same count the points that are not matched after stage `k` have intensity at most `C/L_k`. So almost surely every point is matched at some stage. The matching `M` that we get is invariant.

*The capped mean.* The pairs of stage 0 have length at most 3. By (2) and (3)

    E min(X, m)  <=  3 + sum over k >= 0 of min( C sqrt(log L_k), 2m/L_k ).

Let `m >= 2`, and let `k_0` be the largest `k` with `L_k <= m`. We have `sqrt(log L_k) = 2^(k/2) sqrt(log 2)`. So the terms with `k <= k_0` add up to at most `C 2^(k_0/2) <= C sqrt(log m)`. For `k > k_0` we have `L_k >= 2^(k - k_0 - 1) m`, so these terms add up to at most 4. This is part 2 of Theorem 1. ∎

## 4. The test

Let `φ` be as in Theorem 2. For `s, t > 0` we have `φ(s) <= (1 + s/t) φ(t)`, which is affine in `s`. So the smallest concave function `φ*` above `φ` satisfies `φ <= φ* <= 2φ` for `t > 0`, and we may assume that `φ` is concave; subtracting `φ(0+)` changes neither side of the claim. Then

    φ(t) = b t + ∫ min(t, m) dν(m),     b >= 0,

with a measure `ν >= 0` on `(0,∞)`. Let `K(m) = E min(X, m)` and `J(m) = ∫ from 2 to ∞ of min(t, m) t^(-2) (log t)^(-1/2) dt`. Then

    E φ(X) = b E X + ∫ K dν,       ∫ from 2 to ∞ of φ(t) t^(-2) (log t)^(-1/2) dt = b · ∞ + ∫ J dν,

where `b · ∞ = 0` for `b = 0`. If `b > 0`, both are infinite, since `E X = lim K(m) = ∞` by part 1 of Theorem 1. Let `b = 0`.

For `m >= 3` we have

    J(m) >= ∫ from 2 to m of dt/(t sqrt(log t)) >= c sqrt(log m),
    J(m) <= 2 sqrt(log m) + m ∫ from m to ∞ of t^(-2) (log t)^(-1/2) dt <= C sqrt(log m),

and `c <= J(m) <= C` for `2 <= m <= 3`. The part `m < 2` of both integrals over `ν` is at most a constant times `∫ min(2, m) dν(m) = φ(2) < ∞`, since `K(m) <= m` and `J(m) <= C m`.

- If `∫ J dν` is finite, then for the matching of Theorem 1, where `K(m) <= C sqrt(log m) <= C J(m)` for `m >= 2`, also `E φ(X) < ∞`.
- If `∫ J dν` is infinite, then so is its part over `m >= m_0`, since `J` is bounded on `[2, m_0]` and `ν([2, m_0]) <= φ(2)/2`. There `K(m) >= c sqrt(log m) >= c J(m)` for every invariant matching. So `E φ(X) = ∞`.

This proves Theorem 2. The function `φ(t) = t/log(A+t)^a` with `a > 0`, `A = 2 + e^a` is nondecreasing, since `log(A+t) >= a`. Up to constant factors for large `t` the integral is that of `1/(t (log t)^(a + 1/2))`, which converges exactly if `a > 1/2`. ∎

## 5. Points and Lebesgue measure

Let `B` be replaced by Lebesgue measure `λ`. An invariant coupling is a random measure `q` on `R^2 × R^2` with marginals `λ` and the counting measure of `R`, whose law, jointly with `R`, is invariant under translations. Its capped mean cost is `K(m) = E ∫ min(|x - y|, m) dq(x, y)` over `x` in `[0,1)^2`.

*Lower bound.* Formula (2.32) of the same paper, its Lemma 2.7, is (1) for one Poisson process: the mean of the supremum of `sum over x in R of ζ(x)` over the same functions `ζ`, which have integral 0, is at least `c L^2 sqrt(log L)`. The difference of the sum and the integral of `ζ` is `∫ (ζ(y) - ζ(x)) dq`. So the proof in Section 1 applies.

*Upper bound.* The construction in Section 3 works with masses in place of numbers of points. The charge `Δ(v)`, the number of red points minus the area, has mean 0 and variance `L_k^2`. After stage `k` the mass that is not coupled in `v` is of one kind only, points or area, and has the size `|Δ(v)|`. The numbers `r_v` may be real, points may be divided, and in each `v` one takes from the remaining measure the same part everywhere, and parts that belong together are coupled by the product coupling. The mass that is never coupled has intensity at most `C/L_k` for every `k`, so 0. (2) and (3) hold for the masses. So `K(m) <= C sqrt(log m)` for `m >= 2`.

Section 4 uses only these two bounds. This proves Theorem 3. ∎
