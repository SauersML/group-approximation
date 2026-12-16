---
rg: 2
id: uniform-vanishing-over-all-global-fields-pf
kind: route
title: "Put all groups of bounded rank with compact archimedean points, over all global fields, into one restricted product, and apply Monod's product theorem to functions on the disjoint union of the quotients"
target: uniform-vanishing-over-all-global-fields
requires: [adelic-building-groups-have-no-bounded-cohomology, rational-and-real-points-share-bounded-cohomology, rational-rotations-have-no-bounded-cohomology]
---

[VT] is Monod, J. reine angew. Math. 640 (2010), [arXiv:0710.5361](https://arxiv.org/abs/0710.5361), with the numbers of the journal. [Mo] is Monod's book, Springer Lecture Notes 1758. [FM] is Monod, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3).

## 1. One group for all fields

Fix `n` and `r`. Up to isomorphism there are only countably many global fields, and over each of them only countably many algebraic groups. Let `(K_i, 𝔾_i)`, `i = 1, 2, ...`, be a list of all pairs as in Theorem 1. Put `Γ_i = 𝔾_i(K_i)` and let `G_i` be the group of points of `𝔾_i` over the adeles of `K_i`. `Γ_i` is a lattice in `G_i` (Borel; Behr and Harder; see Step 1 of `rational-and-real-points-share-bounded-cohomology-pf`).

Let `P` be the set of all pairs `(i, v)`, where `v` is a place of `K_i`. For such a pair let `G_(i,v)` be the group of points of `𝔾_i` over the completion at `v`. For every `i` the adelic group `G_i` is a restricted product with respect to compact open subgroups of the `G_(i,v)`, `v` nonarchimedean. For fixed `i` and all but finitely many `v` this subgroup is the stabiliser of a vertex of the building. At the other isotropic nonarchimedean places, finitely many for each `i`, replace it by the stabiliser of some vertex; this does not change `G_i`. After this step there is no exception left, for any `i`. For each `i` only finitely many places are archimedean or anisotropic [VT, Section 5.D]. At these places the whole group `G_(i,v)` is compact, and we take the whole group. Let

    𝒢 = restricted product of all G_(i,v), (i,v) in P.

It is locally compact and second countable. `𝒢` is the product of a compact group (the factors that are archimedean or anisotropic) and of the restricted product over the remaining pairs. The latter satisfies all conditions of `adelic-building-groups-have-no-bounded-cohomology`, as in Step 3 of the proof of `rational-and-real-points-share-bounded-cohomology`: the spherical Weyl groups belong to irreducible root systems of rank at most `r`, so their orders are bounded by a number that depends only on `r`. A product with a compact group changes nothing. So

    H_cb^n(𝒢; R) = 0.                                                         (1)

For every `i` we have `𝒢 = G_i x G^(i)`, where `G^(i)` is the restricted product over the pairs with a different first entry.

## 2. One module for all fields

Let `Ω_i = G_i/Γ_i` with its invariant probability measure, and let `Ω` be the disjoint union of all `Ω_i`, where the measure on `Ω_i` is multiplied by `2^(-i)`. This is a standard probability space. `𝒢` acts on `Ω` and preserves the measure: on `Ω_i` it acts through the projection to `G_i`. Let `V = L^∞(Ω)`. This is a coefficient module of `𝒢`, and it is semi-separable in the sense of [VT], because of the map to `L^2(Ω)`.

**Lemma.** `H_cb^n(𝒢; V) = 0`.

*Proof.* Let `V_0` be the subspace of all functions whose integral over each `Ω_i` is zero. Then `V` is the direct sum of `V_0` and of the space of functions that are constant on each `Ω_i`. The latter is the trivial module `l^∞(N)`.

*The trivial part.* By (1) and the open mapping theorem there is a constant `M_1` such that every cocycle of norm at most 1 in the complex of bounded measurable invariant functions on powers of `𝒢` is a coboundary of a cochain of norm at most `M_1`. A cocycle with values in `l^∞(N)` is a bounded sequence of cocycles with values in `R`. Treat each entry separately. So `H_cb^n(𝒢; l^∞(N)) = 0`.

*The part `V_0`.* Choose `ℓ` with `n < 2ℓ`. For every `i` the group `𝔾_i` is isotropic at infinitely many places. So we can choose a partition of the set of places of `K_i` into `ℓ` sets, each of which contains a place where `𝔾_i` is isotropic. For `j = 1, ..., ℓ` let `𝒢_j` be the restricted product of the `G_(i,v)` over all `i` and all `v` in the `j`-th set for `i`. So `𝒢 = 𝒢_1 x ... x 𝒢_ℓ`. On `Ω_i` the group `𝒢_j` acts through a factor of `G_i` that contains `𝔾_i(K_(i,v))` for some isotropic place `v`. By strong approximation (Margulis, *Discrete subgroups of semisimple Lie groups*, II.6.8) the product of this factor with `Γ_i` is dense in `G_i`. So the factor acts ergodically on `Ω_i`. Hence a function in `V_0` that is fixed by `𝒢_j` is constant on each `Ω_i`, and so it is zero. Thus the space of `𝒢_j`-fixed vectors in `V_0` is zero for every `j`. `V_0` is a weak-* closed invariant subspace of `V`, so it is semi-separable too. Now [VT, Theorem 1.9] says that `H_cb^n(𝒢; V_0) = 0`, because `n < 2ℓ`. ∎

## 3. One constant for all fields

By the Lemma and the open mapping theorem there is a constant `M` such that every cocycle in `L^∞(𝒢^(n+1); V)^𝒢` is the coboundary of a cochain in `L^∞(𝒢^n; V)^𝒢` whose norm is at most `M` times the norm of the cocycle. (This complex computes `H_cb^*(𝒢; V)`, [Mo, Chapter 7]. Here and below `L^∞( . ; V)` means bounded weak-* measurable functions, and integrals of such functions are weak-* integrals.) We show that `M` bounds the `n`-th vanishing modulus of every `Γ_i`.

Fix `i`, and let `c` be a bounded cocycle on `Γ = Γ_i`, that is, a bounded `Γ`-invariant function on `Γ^(n+1)` with coboundary zero. Write `G = G_i` and `G' = G^(i)`.

*From `Γ` to `G`.* Let `β: G -> Γ` be a Borel map with `β(γ x) = γ β(x)`; it exists because `Γ` is a discrete subgroup. Then `f(x_0, ..., x_n) = c(β(x_0), ..., β(x_n))` is a `Γ`-invariant cocycle on `G`, with `|f| <= |c|`.

*From `Γ`-invariant functions to functions with values in `V`.* For a bounded measurable `Γ`-invariant function `f` on `G^(m+1)` put

    F(x_0, ..., x_m)(g Γ) = f(g^{-1} x_0, ..., g^{-1} x_m).

This is well defined, since `f` is `Γ`-invariant. It is a `G`-equivariant map to `L^∞(Ω_i)`. This gives an isometric isomorphism between `L^∞(G^(m+1))^Γ` and `L^∞(G^(m+1); L^∞(Ω_i))^G`, and it commutes with coboundaries. It is onto: for an equivariant `Φ` the function `Φ(g x)(g Γ)` of the pair `(x, g)` does not depend on `g`, by equivariance and Fubini, because the map `(x, g) -> (g x, g)` preserves null sets; as a function of `x` it is the `f` that gives `Φ`.

*From `G` to `𝒢`.* Compose `F` with the projection `𝒢 -> G`, and extend by zero on the other parts of `Ω`. We get a cocycle `F'` in `L^∞(𝒢^(n+1); V)^𝒢` with `|F'| <= |c|`. So `F'` is the coboundary of some `B'` with `|B'| <= M |c|`.

*Back from `𝒢` to `G`.* Restrict the values of `B'` to `Ω_i`. Let `ν'` be a probability measure on `G'` in the class of the Haar measure. For a function `A` on `𝒢^(m+1) = (G x G')^(m+1)` put

    (S A)(x_0, ..., x_m) = integral of A((x_0,y_0), ..., (x_m,y_m)) dν'(y_0) ... dν'(y_m).

`S` commutes with coboundaries and with `G`, it does not increase norms, and `S F' = F`. So `B = S B'` satisfies `d B = F` and `|B| <= M |c|`. By the isomorphism above, `B` corresponds to a `Γ`-invariant function `b_1` on `G^n` with `d b_1 = f`.

*Back from `G` to `Γ`.* Let `D` be the set of all `x` in `G` with `β(x) = 1`. It has positive measure, because its translates by `Γ` cover `G`. Let `ν` be a probability measure on `D` that is absolutely continuous with respect to the Haar measure. Put

    b(γ_1, ..., γ_n) = integral of b_1(γ_1 y_1, ..., γ_n y_n) dν(y_1) ... dν(y_n).

This is `Γ`-invariant, `|b| <= M |c|`, and the same operation commutes with coboundaries. Applied to `f` it gives `c`, because `β(γ y) = γ` for `y` in `D`. So `d b = c`. This proves Theorem 1, with `M(n, r) = M`. ∎

## 4. Infinite extensions

Let `K` and `𝔾` be as in Theorem 2. The group `𝔾` is defined over some subfield `K_1` of `K` which is a global field. The properties connected, simply connected and absolutely almost simple can be tested over an algebraic closure, so they hold over `K_1` too. For every field `E` with `K_1 ⊆ E ⊆ K` and finite degree over `K_1`, the group `𝔾` over `E` satisfies the conditions of Theorem 1, with the same absolute rank `r`:

- In positive characteristic there is nothing to check.
- In part 2 let `v` be an archimedean place of `E`. It comes from an embedding of `E` in the complex numbers. This extends to an embedding of the algebraic extension `K`. Since `K` is totally real, the image of `K` is real. So `v` is real, and `𝔾(E_v)` is compact by assumption.

So the `n`-th vanishing moduli of all groups `𝔾(E)` are at most `M(n, r)`. The group `𝔾(K)` is the directed union of the `𝔾(E)`. A directed union of groups with a common bound for the `n`-th vanishing moduli has `H_b^n = 0` ([arXiv:2111.04305](https://arxiv.org/abs/2111.04305), the proposition in the section on directed unions; the proof is the theorem of Banach and Alaoglu). This holds for every `n >= 1`. ∎

**The examples.** For `GL_d(K)` and `PGL_d(K)` use that `SL_d(K)` is normal in `GL_d(K)` with an abelian quotient, and that `PGL_d(K)` is a quotient of `GL_d(K)` by an abelian normal subgroup. For `SO_d(K)`, `K` the field of totally real algebraic numbers: the form `x_1^2 + ... + x_d^2` is positive definite in every embedding. For `d = 3` and `d >= 5` the simply connected cover `Spin_d` is absolutely almost simple. For `d = 4` it is the product of two copies of the norm one group of the Hamilton quaternions, and a product of two boundedly acyclic groups is boundedly acyclic [FM, Proposition 4.1 (iii)]. So `Spin_d(K)` is boundedly acyclic for `d >= 3`. Its image in `SO_d(K)` is normal with an abelian quotient, and one finishes as in `rational-rotations-have-no-bounded-cohomology-pf`. For `d <= 2` the group is abelian. ∎
