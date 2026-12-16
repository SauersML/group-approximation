---
rg: 2
id: monod-problem-a-gives-every-finite-bounded-dimension-pf
kind: route
title: "Compare SL_2(K) with its real points and read the top degree in the compact dual, a product of spheres of dimension two and three"
target: monod-problem-a-gives-every-finite-bounded-dimension
requires: [rational-and-real-points-share-bounded-cohomology]
---

**Theorem 1.** This is `rational-and-real-points-share-bounded-cohomology` for `K = Q` and `𝔾 = SL_2`.

**Theorem 2.** Let `K` have `a` real and `b` complex places, and let `L = SL_2(R)^a x SL_2(C)^b`. By the same theorem `H_b^n(SL_2(K); R)` is isomorphic to `H_cb^n(L; R)` for all `n`. So we need the last degree in which `H_cb^n(L; R)` is not zero.

*One factor.* By the theorem of van Est, the ordinary continuous cohomology of a connected semisimple group with finite centre is the cohomology of the compact dual of its symmetric space. The symmetric space of `SL_2(R)` is the hyperbolic plane, with compact dual the sphere `S^2`; that of `SL_2(C)` is hyperbolic 3-space, with compact dual `S^3`. So by the hypothesis `H_cb^n(SL_2(R); R)` has dimension one for `n = 0, 2` and is zero otherwise, and `H_cb^n(SL_2(C); R)` has dimension one for `n = 0, 3` and is zero otherwise.

*Lemma (products).* Let `G_1` and `G_2` be locally compact second countable groups such that `H_cb^n(G_i; R)` has finite dimension for every `n`, is nonzero for `n = t_i`, and is zero for `n > t_i`. Then `G_1 x G_2` has the same property with `t_1 + t_2`.

Proof. The space of coboundaries in `H_cb^q(G_1; R)` is the image of a bounded operator between Banach spaces and has finite codimension in the closed space of cocycles, so it is closed. Hence `H_cb^q(G_1; R)` is a Hausdorff space for every `q`, and there is a Hochschild-Serre spectral sequence that converges to `H_cb^(p+q)(G_1 x G_2; R)`, with second page `H_cb^p(G_2; H_cb^q(G_1; R))` (Monod, *Continuous bounded cohomology of locally compact groups*, Propositions 12.2.1 and 12.2.2). The group `G_2` acts trivially on the coefficients, which have finite dimension. So the second page is `H_cb^p(G_2; R) ⊗ H_cb^q(G_1; R)`. All its entries have finite dimension, and they are zero if `p > t_2` or `q > t_1`. This gives finite dimension in all degrees and zero above `t_1 + t_2`. In degree `t_1 + t_2` only the place `(t_2, t_1)` remains. A differential that enters it comes from a place with `q > t_1`, and one that leaves it goes to a place with `p > t_2`. So the entry at this place survives, and it is not zero. ∎

We apply the lemma `a + b - 1` times. The last degree in which `H_cb^n(L; R)` is not zero is `2a + 3b`. So `bcd(SL_2(K)) = 2a + 3b`.

*All values occur.* For all `a, b >= 0` with `a + 2b >= 1` there is a number field with `a` real and `b` complex places. (Take a rational polynomial `f` of degree `a + 2b` with `a` real and `2b` non-real simple roots, and a rational polynomial `g` of the same degree that is irreducible over the `p`-adic numbers for one prime `p`. By weak approximation there is a rational polynomial which is close to `f` in the real topology and close to `g` in the `p`-adic topology. It has the roots of the wanted kind, and it is irreducible.) Every `m >= 2` has the form `2a + 3b`: take `b = 0` if `m` is even and `b = 1` if `m` is odd. ∎

**Remark.** The first version of this proof assumed Problem A for `L` itself and read the top degree from the product of spheres. The reader noted that the two single groups are enough and gave the idea of the lemma. The lemma was written out after the reading. We had no copy of Monod's book, so the numbers of the two propositions are taken from [arXiv:2407.01709](https://arxiv.org/abs/2407.01709), which uses them for the same purpose.

**Theorem 3.** Put `G = SL_2^±(Q)` and `N = SL_2(Q)`, a normal subgroup of index two. Let `s` be the diagonal matrix with entries 1 and -1; it represents the other coset. For a normal subgroup of finite index the restriction is an isomorphism from `H_b^n(G; R)` to the invariants of `G/N` in `H_b^n(N; R)`; the transfer, that is, the average over the two cosets, gives the inverse on the invariants.

By `rational-and-real-points-share-bounded-cohomology` the inclusion induces an isomorphism from `H_cb^n(SL_2(R); R)` to `H_b^n(N; R)`. Conjugation by `s` is defined on both groups and commutes with the inclusion. So `H_b^n(G; R)` is isomorphic to the space of classes in `H_cb^n(SL_2(R); R)` that are fixed under conjugation by `s`.

Suppose that Problem A holds for `SL_2(R)`. Then `H_cb^n(SL_2(R); R)` is zero for `n` different from 0 and 2. In degree two it is spanned by the class of the area of geodesic triangles in the hyperbolic plane. The matrix `s` acts on the hyperbolic plane by an isometry that reverses the orientation. So it changes the sign of this class, and no nonzero class in degree two is fixed. Hence `H_b^n(G; R) = 0` for all `n > 0`, while `H_b^2(N; R)` has dimension one.

Without the hypothesis the argument works in the degrees 1 to 4, because there `H_cb^n(SL_2(R); R)` is known: it is zero in degree 1 (always), in degree 3 (Burger and Monod) and in degree 4 (Hartnick and Ott), and it has dimension one in degree 2. ∎
