---
rg: 2
id: monod-problem-a-gives-every-finite-bounded-dimension-pf
kind: route
title: "Compare SL_2(K) with its real points and read the top degree in the compact dual, a product of spheres of dimension two and three"
target: monod-problem-a-gives-every-finite-bounded-dimension
requires: [rational-and-real-points-share-bounded-cohomology]
---

**Theorem 1.** This is `rational-and-real-points-share-bounded-cohomology` for `K = Q` and `𝔾 = SL_2`.

**Theorem 2.** Let `K` have `a` real and `b` complex places, and let `L = SL_2(R)^a x SL_2(C)^b`. By the same theorem `H_b^n(SL_2(K); R)` is isomorphic to `H_cb^n(L; R)` for all `n`. By the hypothesis this is isomorphic to the ordinary continuous cohomology `H_c^n(L; R)`.

The group `L` is connected and semisimple with finite centre. By the theorem of van Est, `H_c^n(L; R)` is isomorphic to `H^n(X_u; R)`, where `X_u` is the compact dual of the symmetric space of `L`. The symmetric space of `SL_2(R)` is the hyperbolic plane, with compact dual the sphere `S^2`; that of `SL_2(C)` is hyperbolic 3-space, with compact dual `S^3`. So `X_u` is the product of `a` spheres of dimension 2 and `b` spheres of dimension 3. It is a closed orientable manifold of dimension `2a + 3b`. Its cohomology is nonzero in this degree and zero above. So `bcd(SL_2(K)) = 2a + 3b`.

*All values occur.* For all `a, b >= 0` with `a + 2b >= 1` there is a number field with `a` real and `b` complex places. (Take a rational polynomial `f` of degree `a + 2b` with `a` real and `2b` non-real simple roots, and a rational polynomial `g` of the same degree that is irreducible over the `p`-adic numbers for one prime `p`. By weak approximation there is a rational polynomial which is close to `f` in the real topology and close to `g` in the `p`-adic topology. It has the roots of the wanted kind, and it is irreducible.) Every `m >= 2` has the form `2a + 3b`: take `b = 0` if `m` is even and `b = 1` if `m` is odd. ∎

**Remark (from the reader).** It is enough to assume Problem A for the two groups `SL_2(R)` and `SL_2(C)`. Then their bounded cohomology has finite dimension in every degree, so it is Hausdorff, and there is a Hochschild-Serre spectral sequence for a product `G_1 x G_2` with second page `H_cb^p(G_1) ⊗ H_cb^q(G_2)`. If the top degrees are `p_0` and `q_0`, then no differential enters or leaves the place `(p_0, q_0)`. So the top degree of the product is `p_0 + q_0`.

**Theorem 3.** Put `G = SL_2^±(Q)` and `N = SL_2(Q)`, a normal subgroup of index two. Let `s` be the diagonal matrix with entries 1 and -1; it represents the other coset. For a normal subgroup of finite index the restriction is an isomorphism from `H_b^n(G; R)` to the invariants of `G/N` in `H_b^n(N; R)`; the transfer, that is, the average over the two cosets, gives the inverse on the invariants.

By `rational-and-real-points-share-bounded-cohomology` the inclusion induces an isomorphism from `H_cb^n(SL_2(R); R)` to `H_b^n(N; R)`. Conjugation by `s` is defined on both groups and commutes with the inclusion. So `H_b^n(G; R)` is isomorphic to the space of classes in `H_cb^n(SL_2(R); R)` that are fixed under conjugation by `s`.

Suppose that Problem A holds for `SL_2(R)`. Then `H_cb^n(SL_2(R); R)` is zero for `n` different from 0 and 2. In degree two it is spanned by the class of the area of geodesic triangles in the hyperbolic plane. The matrix `s` acts on the hyperbolic plane by an isometry that reverses the orientation. So it changes the sign of this class, and no nonzero class in degree two is fixed. Hence `H_b^n(G; R) = 0` for all `n > 0`, while `H_b^2(N; R)` has dimension one.

Without the hypothesis the argument works in the degrees 1 to 4, because there `H_cb^n(SL_2(R); R)` is known: it is zero in degree 1 (always), in degree 3 (Burger and Monod) and in degree 4 (Hartnick and Ott), and it has dimension one in degree 2. ∎
