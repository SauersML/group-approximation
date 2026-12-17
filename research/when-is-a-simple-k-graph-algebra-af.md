---
rg: 2
id: when-is-a-simple-k-graph-algebra-af
kind: claim
title: "A simple k-graph algebra with a graph trace is AF exactly if the periodic paths are a null set, K_1 is 0 and K_0 is torsion-free, given preprints of 2026; the 2-graph in Figure 3 of Evans and Sims is AF"
distinct_from:
  evans-sims-2-graph-algebra-is-af: "that is the 2-graph of their Remark 6.13; this is a general criterion, and the 2-graph of their Remark 6.14."
  k-graph-algebras-with-null-periodic-paths: "that is about nuclear dimension; this uses it to decide real rank zero and AF."
---
**Status.** Written by hand on 2026-12-16. An AI referee read the whole page and found it correct, given the preprints below. Two passages come from this referee: the proof of Theorem E, and the comparison of clopen sets in the proof of Theorem D. A second AI referee, independent of both, read these two passages and found them correct. No human has reviewed the page, and there is no Lean proof.

**What rests on preprints.** The statements marked "given the preprints" use Theorem 1 or 2 of the page `k-graph-algebras-with-null-periodic-paths`. These rest on preprints of autumn 2026: Elek and Timár ([arXiv:2610.06713](https://arxiv.org/abs/2610.06713)), Liu, Ma and Wu ([arXiv:2610.08511](https://arxiv.org/abs/2610.08511)), and Glasner and Liu ([arXiv:2609.23702](https://arxiv.org/abs/2609.23702)), on which both build. Theorem D does not use them.

D. G. Evans and A. Sims ([arXiv:1112.4549](https://arxiv.org/abs/1112.4549)) ask in the title of their paper when the algebra of a higher-rank graph is AF, and answer it for unital algebras. This page treats simple algebras. `Λ` is always a row-finite `k`-graph without sources, with countably many vertices. Graph traces `g`, their measures `μ_g`, and periodic paths are as on the page above.

## Statements

**Theorem A.** Let `C*(Λ)` be simple.
1. If `C*(Λ)` has real rank zero, then for every graph trace `g` the periodic paths are a null set for `μ_g`. The converse holds given the preprints.
2. If `C*(Λ)` is AF, then the periodic paths are a null set for every graph trace, there is a graph trace, `K_1(C*(Λ)) = 0`, and `K_0(C*(Λ))` is torsion-free. The converse holds given the preprints.

For 2-graphs the K-theory can be read off the skeleton. Let `M_1, M_2` be the vertex matrices, and `T_i = 1 - M_i^t` on the group `ZΛ^0` of the functions with finite support.

**Theorem B** (given the preprints)**.** Let `Λ` be a cofinal 2-graph that has a graph trace. Suppose:
- (S) the group of automorphisms of the skeleton has finitely many orbits of vertices, and for all `w` and all `m ≠ n` with `m ∧ n = 0` the row `w` of `M^m` is different from the row `w` of `M^n`.

Then `C*(Λ)` is simple, has nuclear dimension at most 1 and real rank zero, and up to stable isomorphism it depends only on the skeleton if `T_1` and `T_2` have no common kernel. It is AF if and only if
- (K) `T_1 r + T_2 s = 0` holds only for `(r,s) = (T_2 t, -T_1 t)`, `t ∈ ZΛ^0`, and `ZΛ^0 / (T_1 ZΛ^0 + T_2 ZΛ^0)` is torsion-free.

The conditions (S) and (K) do not see the factorisation rules. Here is a family where they are easy.

**Theorem C** (given the preprints)**.** Let `P ≠ Q` be nonzero Laurent polynomials in `x = (x_1, ..., x_r)`, `r >= 1`, with coefficients in `{0, 1, 2, ...}`. Let the vertices be `Z^r × Z`. The coefficient of `x^u` in `P` is the number of edges of degree (1,0) from `(α+u, j+1)` to `(α,j)`, and in the same way for `Q` and the degree (0,1). Suppose:
- (a) the differences of the exponents that occur in `P` or `Q` generate `Z^r`;
- (b) for each `ℓ ∈ R^r`, `ℓ ≠ 0`, the maximum of `ℓ` on the exponents of `P` is different from the maximum of `ℓ` on the exponents of `Q`;
- (c) `P(χ) = Q(χ)` for some `χ` with positive coordinates.

Then for every 2-graph `Λ` with this skeleton `C*(Λ)` is simple, has nuclear dimension at most 1 and real rank zero, `K_1 = 0`, and

    K_0(C*(Λ)) = Z[x, 1/x, 1/P] / (P - Q).

It is AF if and only if this group is torsion-free, for example if the coefficients of `P - Q` have no common divisor. Up to stable isomorphism it does not depend on the factorisation rules.

*Example.* `r = 1`, `P = 1 + x`, `Q = 1 + 1/x` is the skeleton of Evans and Sims. Here `P - Q = x - 1/x`, `χ = 1`, and `K_0 = Z[1/2]`. For `r = 1` condition (b) says that `P` and `Q` have different highest exponents and different lowest exponents. If the highest and the lowest exponent of `P` are both larger than those of `Q`, then (c) is automatic.

**Theorem D.** Let `𝒳` be the 2-graph of Evans and Sims, Remark 6.14 and Figure 3. Then `C*(𝒳)` is a simple AF algebra. It has one trace up to scaling, and `K_0(C*(𝒳)) = Z[√2, 1/2]` with the order of the real numbers.

About this graph they write that their results "shed little light" on examples like it, and that "substantially different techniques" seem to be required.

## Proof of Theorem A

If there is no graph trace, `C*(Λ)` is purely infinite and simple (Theorem 2 of the page above). So it has real rank zero and is not AF. (For "not AF" the preprints are not needed: the paragraph "AF" below shows that an AF algebra gives a graph trace.) Let there be a graph trace. Let `A` be the corner at a vertex `v`, `G` the path groupoid restricted to `X = Z(v)`, and `M` the set of the invariant probability measures on `X`. If `X` is finite, `A` is a matrix algebra and all is clear. Let `X` be infinite. Real rank zero, AF, and the K-groups are the same for `A` and `C*(Λ)`.

**Periodic paths of positive measure exclude real rank zero.** Let `μ ∈ M` come from `g`, and let the periodic paths have positive measure. Then there are a `p ∈ Z^k`, `p ≠ 0`, and a compact open bisection `B` of arrows of degree `p`, such that the set `F` of the points that `B` fixes has positive measure. For `t` in the torus `T^k` put

    τ_t(f) = integral over x of the sum of f(h) t^(d(h)) over the isotropy arrows h at x,  with respect to μ.

This is a tracial state. For `t = 1` and each `x` the sum is the state that is induced from the trivial character of the isotropy group, and `G` is amenable, so it is defined on `C*_r(G)`. The trace property holds because `μ` is invariant and arrows do not change the degree of isotropy elements. And `τ_t = τ_1 ∘ γ_t` with the gauge automorphism `γ_t`. For a projection `q` the projections `γ_t(q)` and `q` are joined by a continuous path of projections. So `τ_t(q) = τ_1(q)`. If `A` has real rank zero, the projections span a dense subspace, and `τ_t = τ_1` for all `t`. But `τ_t(1_B) = t^p μ(F)`, a contradiction.

**The converse.** Let the periodic paths be a null set for every graph trace. By Theorem 1 of the page above `A` absorbs `Z`. Its tracial states correspond to `M`. We show that the image of `K_0(A)` in the space `Aff(M)` of continuous affine functions is dense. The functions `μ -> ∫ f dμ`, `f ∈ C(X)`, are dense in `Aff(M)`. So the real combinations of the functions `μ -> μ(V)`, `V` clopen, are dense. By Step 3 of the proof of Theorem 1 of the page above, `V` contains `n` disjoint equivalent clopen sets up to a rest of measure less than `ε`, for all `μ` at the same time. The union of `k` of them has measure `(k/n) μ(V)` up to `ε`. So each real multiple of `μ(V)` is approximated by integer combinations of the classes `[1_U]`. By a theorem of M. Rørdam (*The stable and the real rank of Z-absorbing C\*-algebras*, 2004) `A` has real rank zero. This proves part 1.

**AF.** If `A` is AF, it has real rank zero, `K_1 = 0`, and torsion-free `K_0`, and as a simple AF algebra it has a trace, so there is a graph trace. Now let the conditions hold, and let `H = K_0(A)`. Since `A` absorbs `Z`, `H` is weakly unperforated (Gong, Jiang and Su), and an element is positive and not 0 exactly if all traces are positive on it. (Every state on `K_0` comes from a trace, by Blackadar and Rørdam and, for exact algebras, Haagerup.) `H` is torsion-free, `M` is a Choquet simplex, and `H` has dense image in `Aff(M)`. By E. G. Effros, D. E. Handelman and C.-L. Shen (*Dimension groups and their affine representations*, 1980), `H` is a simple dimension group with state space `M`. So there is a unital simple AF algebra `B` with the same ordered `K_0`, the same unit class and the same traces. `K_1(B) = 0 = K_1(A)`. By classification `A ≅ B`. ∎

## Proof of Theorem B

*The test of Proposition 3 of the page above.* Since `Λ` is cofinal, each graph trace is positive everywhere. For fixed `m, n, w` the distance of `π_m^w` and `π_n^w` is half the sum of `|M^m(w,u) - M^n(w,u)| g(u)/g(w)` over `u`. This is positive by (S). The graph traces with `g(w) = 1` form a compact set: `g(u)` is bounded for each `u` by cofinality, and limits are graph traces. The distance depends only on finitely many values of `g`, and continuously. So it has a positive minimum `c(w)`. Automorphisms of the skeleton carry graph traces to graph traces. So `c(w)` depends only on the orbit of `w`, and there are finitely many orbits.

So the periodic paths are a null set for each graph trace. The measures have full support, so the paths that are not periodic are dense, and `C*(Λ)` is simple. Theorem 2 of the page above and Theorem A give the rest: by D. G. Evans ([arXiv:math/0406458](https://arxiv.org/abs/math/0406458), Proposition 3.16) `K_1` is the group in the first half of (K), and `K_0` is the sum of the quotient in the second half and the common kernel of `T_1, T_2`, which is a subgroup of `ZΛ^0` and torsion-free. The dependence on the skeleton is Theorem 4 of the page above. ∎

## Proof of Theorem C

`P Q = Q P`, so there are 2-graphs with this skeleton, one for each choice of bijections.

*Cofinal.* Let `z` be an infinite path from `(α,j)` and `w = (β,l)`. The vertex `z(n,n)` is `(α + u, j + 2n)`, where `u` is a sum of `n` exponents of `P` and `n` exponents of `Q`. Let `E` be the set of all exponents of `P` and `Q`, and `C` its convex hull. `w` is joined with `(β + u', l + N)` if `u'` is a sum of `N` elements of `E`. By (b), for each `ℓ ≠ 0` the maximum of `ℓ` on `(conv P + conv Q)/2` is smaller than its maximum on `C`. So `(conv P + conv Q)/2` is in the interior of `C`, and `u + α - β` has a distance from the boundary of `(2n + j - l) C` that tends to infinity. By (a) and a theorem of A. G. Khovanskii, for large `N` all points of the right class of the lattice in `N C` whose distance from the boundary is larger than a constant are sums of `N` elements of `E`. All points `u + α - β` are in the right class, since the differences generate `Z^r`. So `w` is joined with `z(n,n)` for large `n`.

*Condition (S).* The translations act transitively on the vertices. The row `(α,j)` of `M^m` is given by the coefficients of `P^(m_1) Q^(m_2)`, in the level `j + m_1 + m_2`. Let `m = (d,0)`, `n = (0,e)`, not both 0. For `d ≠ e` the levels are different, and also for `m = 0` and any `n ≠ 0`. For `d = e` we need `P^d ≠ Q^d`. This is true, since `P ≠ Q` have nonnegative coefficients.

*Graph trace.* `g(α,j) = χ^α P(χ)^(-j)` is one, by (c).

*K-theory.* `ZΛ^0` is the ring `R = Z[x, 1/x, y, 1/y]`, and `T_1, T_2` are the multiplications with `1 - P y` and `1 - Q y`. They have degree 1 in `y` and content 1, so they are prime in the factorial ring `R`. They are not associated: a unit is `± x^u y^i`, and it carries the constant term 1 to 1 only if it is 1, and `P ≠ Q`. So the first half of (K) holds, and the common kernel is 0. In the quotient `y` is the inverse of `P` and of `Q`. So it is `Z[x, 1/x, 1/P]/(P - Q)`.

*Torsion.* Let the coefficients of `P - Q` have no common divisor, and let `q` be a prime number with `q a ∈ (P - Q)` in the ring `R' = Z[x, 1/x, 1/P]`. Then `P - Q` divides `q a P^i` in `Z[x, 1/x]` for some `i`. As `q` does not divide `P - Q`, it divides the other factor, and `a ∈ (P - Q)`. ∎

## Proof of Theorem D

This proof does not use the preprints.

The vertices are `Z^2`. We read the edges from Figure 3: the vertex `(a,b)` is the range of the edges of degree (1,0) from `(a-1,b)` and `(a-1,b+1)`, and of the edges of degree (0,1) from `(a,b-1)` and `(a-1,b-1)`. Write a step to the left as `u` and a step up as `v`. Then the transposed vertex matrices are the multiplications with

    P = u(1+v),   Q = (1+u)/v    in R = Z[u, 1/u, v, 1/v].

All coefficients of `P Q` are 1, so there is exactly one 2-graph with this skeleton, as Evans and Sims say.

*Cofinal.* The vertices that are joined with `w` are `w` plus all steps `u^s v^t` with `s >= 0` and `t <= s`, since these are the products of powers of `uv` and `1/v`. Let `z` be an infinite path. From its range to `z(n,n)` the step is `u^s v^t` with `s >= n` and `t <= 0`. So `w` is joined with `z(n,n)` for large `n`.

*Condition (S).* The translations are transitive. `P` and `Q` are, up to units, the different primes `1+v` and `1+u`. So `P^d Q^e = 1` with integers `d, e` only for `d = e = 0`.

*One graph trace.* The graph traces with value 1 at a fixed vertex form a compact convex set (proof of Theorem B). Let `g` be an extreme point. For each of the four steps, the function `w -> g(` step `· w)` is again a graph trace, and `g` minus this function is the sum of other such functions. So it is a multiple of `g`. The steps generate `Z^2`. So `g` is an exponential function `(u,v)` with `u, v > 0` and `P = Q = 1`. This means `v = 1 + u` and `u(2+u) = 1`. So `u = √2 - 1`, `v = √2`. There is only one extreme point, so by Krein and Milman only one graph trace.

*Clopen sets can be compared by their measure.* Let `μ` be the invariant probability measure on the paths `X` with a fixed range. Write `[w]` for a cylinder set with source `w`. Sets with the same source are equivalent by compact open bisections. We use two ways to cut a cylinder set: `[w] = [w/v] + [uw/v]` along the edges of degree (0,1), and `[w] = [uw] + [uvw]` along those of degree (1,0). If we cut the piece `[uvw]` once more, along (0,1), we get

    [w] = 2 [uw] + [u^2 w].

Let `U, V ⊂ X` be clopen with `μ(U) < μ(V)`. Cut both along (0,1) until all sources are in one row `v^(-T)`. Then use the formula until all sources are `u^S v^(-T)` or `u^(S+1) v^(-T)`. Now `U` and `V` are given by vectors in `N^2`, the numbers of pieces of the two kinds. Going from `S` to `S+1` is the multiplication with the matrix `N = [[2,1],[1,0]]`. All entries of `N^2` are positive, and `(1, √2 - 1)` is a left eigenvector of `N`. It is the measure, up to a factor. So by Perron and Frobenius the difference of the two vectors is positive after enough steps. Then `V` has at least as many pieces of each kind as `U`, and this gives a compact open bisection from `U` into `V`.

*Absorption of `Z`.* By Proposition 3 of the page `k-graph-algebras-with-null-periodic-paths` the periodic paths are a null set. So all conditions of Theorem 2 of the page `evans-sims-2-graph-algebra-is-af` hold, and the corner `A` at a vertex absorbs `Z`. As there, `A` has exactly one tracial state.

*K-theory.* `1 - P = 1 - u - uv` and `v(1 - Q) = v - 1 - u` are prime and not associated. So the first half of (K) holds and the common kernel is 0. In the quotient `v = 1 + u` and `u^2 + 2u = 1`. So `u` is a unit, `v^2 = 2`, and the quotient is `Z[v, 1/v]/(v^2 - 2) = Z[√2, 1/2]`. The trace is the embedding into the real numbers. Its image is dense. So the last part of the proof of Theorem A applies, and `A` is AF. ∎

`Z[√2, 1/2]` is the limit of `Z[√2]` under multiplication with `2 + √2`. So `A` is the AF algebra of the stationary Bratteli diagram with the matrix `[[2,2],[1,2]]` and the first unit vector as unit.

## Skeletons that are invariant under translations

Let the vertices be `Z^r`, and let the transposed vertex matrices be the multiplications with `P` and `Q`, Laurent polynomials with nonnegative integer coefficients, in `R = Z[Z^r]`. Let the 2-graph `Λ` with this skeleton be cofinal, and let `P(χ) = Q(χ) = 1` for some `χ` with positive coordinates.

**Theorem E** (the "if" given the preprints)**.** `C*(Λ)` is AF if and only if `1 - P` and `1 - Q` have no common factor in `R` except units, and `R/(1-P, 1-Q)` is torsion-free.

*Proof.* The two conditions are (K). They are necessary, because an AF algebra has `K_1 = 0` and torsion-free `K_0`. Now let them hold. By Theorem B we have to show that `P^d Q^e ≠ 1` for all integers `(d,e) ≠ (0,0)`. Suppose `P^d Q^e = 1`. Let `c` be the greatest common divisor of `d` and `e`. Then `P^(d/c) Q^(e/c)` is a root of unity in the field of fractions of `R` and positive at `χ`, so it is 1. So we may take `c = 1`. Then `P` and `Q` are integer powers of one element `T = P^a Q^b` of the field of fractions. If `P = Q = 1`, there is a common factor. Otherwise a positive power of `T` or of `1/T` is in `R`. `R` is integrally closed, so `T` or `1/T` is in `R`; let it be `T`. Then `1 - T` divides `1 - P` and `1 - Q` in `R`. (If one of them is a negative power of `T`, then `T` is a unit of `R`.) And `1 - T` vanishes at `χ`, so it is not a unit. This is a contradiction. ∎

The condition on common factors cannot be left out. For `r = 1` and `P = Q = x + x^2` the skeleton is cofinal, `x = (√5 - 1)/2` is a solution, and `R/(1-P) = Z[x]/(x^2 + x - 1)` is torsion-free. One 2-graph with this skeleton is a pullback of a 1-graph `E`, with the algebra `C*(E) ⊗ C(T)` (A. Kumjian and D. Pask, [arXiv:math/0007029](https://arxiv.org/abs/math/0007029), Corollary 3.5). It is neither simple nor AF.

## What was known

- D. Pask, I. Raeburn, M. Rørdam and A. Sims ([arXiv:math/0512254](https://arxiv.org/abs/math/0512254), 2005, Theorem 7.2) treat rank-2 Bratteli diagrams in which all red cycles have length 1. With one vertex in each level they determine when the algebra has real rank zero. Their condition says exactly that the periodic paths are a null set. So part 1 of Theorem A is known in this case. These algebras are never AF.
- D. Pask, A. Sierakowski and A. Sims ([arXiv:1503.08517](https://arxiv.org/abs/1503.08517), Example 6.3) use this to give a simple 2-graph algebra, not purely infinite, that does not have real rank zero.
- K. Li and J. Zhang ([arXiv:2401.15546](https://arxiv.org/abs/2401.15546)) and A. Miller and E. Scarparo ([arXiv:2603.04020](https://arxiv.org/abs/2603.04020)): an invariant measure extends to only one trace exactly if almost every point has trivial isotropy. The traces `τ_t` above are a case of this.
- Evans and Sims: AF in the unital case, and necessary conditions in general.

## Printed questions this touches

- Evans and Sims, Remark 6.13: is `C*(Λ_II)` AF? Yes, by Theorem C, and by the page `evans-sims-2-graph-algebra-is-af`, which does not need the preprints. G. Kopsacheilis and W. Winter ([arXiv:2508.04837](https://arxiv.org/abs/2508.04837), page 5) mention the same question, and so does D. Pask ([arXiv:2607.27691](https://arxiv.org/abs/2607.27691), Remark 3.10).
- Evans and Sims, Remark 6.14: the 2-graph `𝒳` of their Figure 3. Its algebra is AF, by Theorem D.
- Evans and Sims, page 7: they had no `k`-graph with an algebra that is not AF and in which this could not be seen by a generalised cycle. I. Mitscher found one (Example 2.10 of I. Mitscher and J. Spielberg, [arXiv:2106.14032](https://arxiv.org/abs/2106.14032)). So for infinitely many vertices the absence of generalised cycles does not imply AF. In the simple case the exact condition is Theorem A.
- A. an Huef and D. P. Williams ([arXiv:2412.10241](https://arxiv.org/abs/2412.10241), page 2): do simple 2-graph algebras have finite nuclear dimension? Yes if they have real rank zero, by Theorem A. For most of the others see the page `nuclear-dimension-of-simple-k-graph-algebras`.

## Not done

- A thorough search for earlier versions of Theorems A to E. In a few web searches on 2026-12-16 we found none, apart from the case named under "What was known". MathSciNet and zbMATH were not searched.
- Algebras that are not simple. The proof that periodic paths of positive measure exclude AF works for them too.
- Condition (S) with infinitely many orbits. Then the test of Proposition 3 has to be checked for each graph.
