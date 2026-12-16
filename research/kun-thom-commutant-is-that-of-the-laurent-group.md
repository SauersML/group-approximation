---
rg: 2
id: kun-thom-commutant-is-that-of-the-laurent-group
kind: claim
title: "In every tracial matrix model of a Kun–Thom group, whatever commutes with the elementary group over polynomials commutes with the elementary group over Laurent polynomials"
distinct_from:
  kazhdan-compression-pairs-normalize-all-tracial-models: "That is for all compression pairs of Kazhdan groups and rests on the theorem on internal commutants; this is for the pairs of Kun and Thom's Theorem E, and its proof does not use that theorem."
  kt-centralizer-normalization-hs: "That asks for all infranormal Kazhdan pairs; this is for one family of pairs, and for all homomorphisms."
---

Let `q` be a prime power and `r, d >= 3`. As in Theorem E of Kun and Thom ([arXiv:2608.06222](https://arxiv.org/abs/2608.06222)) put

    Γ = EL_r(F_q[x_1, ..., x_d]),    N = EL_r(F_q[x_1^(±1), ..., x_d^(±1)]),    G = N ⋊ SL_d(Z),

where `SL_d(Z)` acts by monomial substitutions.

**Theorem.** Let `M` be a tracial ultraproduct of matrix algebras `M_(d_k)(C)` over a nonprincipal ultrafilter on the natural numbers. For every homomorphism `σ` from `G` to the unitary group of `M`,

    σ(Γ)' ∩ M = σ(N)' ∩ M.

So `σ(G)` normalizes `σ(Γ)' ∩ M`.

**The picture.** Three of the variables are read as the monomials `u^2, uv, v^2` of binary quadratic forms. Then `Γ` belongs to the forms with coefficients `>= 0`, that is, to the arc between the directions `u` and `v` on the projective line. The modular group acts on the arcs. Its element of order 2 exchanges this arc with the complementary one, and its element of order 3 moves the complementary arc into this one, in both directions. This is a branching pair of Kazhdan groups inside a residually finite group, and the two groups do not commute.

**The pair, for use elsewhere.** Let `D` be the group `EL_r` over the polynomials in `x_1, x_2^(-1), x_3` and the other `x_l`. Then `(Γ, D)` is a branching pair in `G` in the sense of `branching-kazhdan-pairs-have-equal-commutants`, both groups have property (T), and `D` is not contained in `Γ`.

**What is known.** The conclusion is known for all compression pairs of Kazhdan groups: Alekseev, Liu and Thom, [arXiv:2609.37761](https://arxiv.org/abs/2609.37761), with Thom, [arXiv:2609.27795](https://arxiv.org/abs/2609.27795), and Liu's manuscript of 20 September 2026. For permutation models it is due to Kun and Thom. What is added here is a proof for the pairs of Theorem E that does not use that commutants of Kazhdan groups are internal. It rests on `branching-kazhdan-pairs-have-equal-commutants`, a result of this repository.
We found no earlier proof of this kind on arXiv or in this repository (searched on 16 December 2026).

## Attempts

* *Two variables and `SL_2(Z)`, the pair of `commutants-normalized-without-ambient-gap`.* The method of this page needs a branching pair of monoids. With two variables, for monoids from pointed cones and elements of `SL_2(Z)`, only the useless case of two equal monoids occurs. For a monoid `T` in `Z^2` write `Γ_T = EL_r(F_q[T])`. Let `T` and `S` be submonoids of `Z^2`, each the set of all integer points of a closed convex cone that contains no line, and let `y` be in `SL_2(Z)` with `yT` and `y^(-1)T` in `S`. As `y + y^(-1) = tr(y)`, the vector `tr(y)v` is in `S` for every `v` in `T`. If the trace is positive, then `T` is in `S`. If it is negative, then `-T` is in `S`. If it is 0, then `yv` and `-yv` are in `S`, so `T = 0`. Now let `(Γ_T, Γ_S)` be a branching pair, with `T` and `S` not 0 and with the elements of `X` and `Y` taken from `SL_2(Z)`. By this remark in both directions `S = T` or `S = -T`; other combinations put a line into a cone. If `S = -T`, then every `x` in `X` has `xT` and `x^(-1)T` in `-T`, so `xT = -T`. For `x_1`, `x_2` this gives `x_1^(-1)x_2T = T`, but `x_1^(-1)x_2` is in `X` too, a contradiction. So `S = T`, and nothing is gained. With three variables the group `SL_2(Z)` acts on quadratic forms, and `y + y^(-1)` is no longer a number. It would help to know a branching pair for two variables that does not come from cones, or whose elements are not in `SL_2(Z)`. Not continued here (closed on 16 December 2026).
