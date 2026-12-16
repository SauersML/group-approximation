---
rg: 2
id: rational-and-real-points-share-bounded-cohomology-pf
kind: route
title: "The rational points are an irreducible lattice in a product of as many factors as we like; the finite adelic factors are boundedly acyclic"
target: rational-and-real-points-share-bounded-cohomology
requires: [adelic-building-groups-have-no-bounded-cohomology]
---

[VT] is Monod, J. reine angew. Math. 640 (2010), 167-202, [arXiv:0710.5361](https://arxiv.org/abs/0710.5361), with the numbers of the journal. [Mo] is Monod's book, Springer Lecture Notes 1758. [FM] is Monod, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3).

We prove the general statement, with an infinite set `S` of places that contains the archimedean ones. If `S` is the set of all places, then `C` is trivial and `Γ = 𝔾(K)`.

**Step 0. Reduction to absolutely almost simple groups.** Let `𝔾` be almost `K`-simple and simply connected. Then there are a finite separable extension `K'` of `K` and an absolutely almost simple, simply connected group `𝔾'` over `K'` such that `𝔾` is the restriction of scalars of `𝔾'` (Borel and Tits, *Groupes réductifs*, 6.21). So `𝔾(K) = 𝔾'(K')`, and `𝔾(K_v)` is the product of the `𝔾'(K'_w)` over the places `w` of `K'` above `v`. The set of places above `S` is infinite and contains the archimedean ones. So we may assume that `𝔾` is absolutely almost simple.

**Step 1. A lattice.** `𝔾(K)` is a lattice in `𝔾(A_K)` (Borel; Behr and Harder in positive characteristic; Margulis, *Discrete subgroups of semisimple Lie groups*, I.3.2.2). For a set `R` of places let `G_R` be the restricted product of the `𝔾(K_v)`, `v` in `R`. The group `U = G_S x C` is open in `𝔾(A_K)`, and `Γ = 𝔾(K) ∩ U`. So `Γ` is a lattice in `U`: the space `U/Γ` is an open subset of `𝔾(A_K)/𝔾(K)`. The projection `U -> G_S` has the compact kernel `C`. So the image of `Γ` in `G_S` is again a lattice. The projection is injective on `Γ`, because `𝔾(K)` embeds in each `𝔾(K_v)`. We consider `Γ` as a lattice in `G_S`.

**Step 2. It is irreducible.** Let `v` in `S` be a place where `𝔾` is isotropic. By strong approximation `𝔾(K) · 𝔾(K_v)` is dense in `𝔾(A_K)` (Margulis, II.6.8). As `U` is open and contains `𝔾(K_v)`, the intersection with `U`, which is `Γ · 𝔾(K_v)`, is dense in `U`. So `Γ · 𝔾(K_v)` is dense in `G_S`.

`𝔾` is isotropic at almost all places; [VT, Section 5.D] quotes Springer for this. Let `n` be given and choose `ℓ` with `n < 2ℓ`. Since `S` is infinite, there is a partition of `S` into `ℓ` sets `S_1, ..., S_ℓ`, each of which contains an isotropic place. Then

    G_S = G_{S_1} x ... x G_{S_ℓ},

every factor is locally compact and second countable, and `Γ · G_{S_j}` is dense in `G_S` for every `j`. So `Γ` is an irreducible lattice in the sense of [VT], and [VT, Corollary 1.12] says that the restriction

    H_cb^n(G_S; R) -> H_b^n(Γ; R)

is an isomorphism, because `n < 2ℓ`. As `ℓ` was arbitrary, this holds for all `n`. (For the set of all places this is Monod's proof of [VT, Corollary 1.14].)

**Step 3. The nonarchimedean part.** We have `G_S = L x A x G_I`, where `L` is the archimedean part, `A` is the product of the groups `𝔾(K_v)` over the finitely many nonarchimedean `v` in `S` where `𝔾` is anisotropic, and `I` is the set of the remaining places. The group `A` is compact.

We apply `adelic-building-groups-have-no-bounded-cohomology` to `G_I`. For `v` in `I` the group `𝔾(K_v)` acts on its Bruhat-Tits building. The building is irreducible, since `𝔾` is absolutely almost simple; it is locally finite; the action is proper and strongly transitive with respect to the complete system of apartments, which are the apartments of the maximal split tori, as `K_v` is complete; and it preserves types, since `𝔾` is simply connected. For almost all `v` the compact open subgroup in the restricted product is `𝔾(O_v)`, for a fixed model of `𝔾`, and for almost all `v` this is a hyperspecial subgroup, which is the stabiliser of a vertex (Tits, *Reductive groups over local fields*, 3.8 and 3.9.1). The spherical Weyl group of the building at `v` is the Weyl group of an irreducible root system whose rank is the `K_v`-rank of `𝔾`. This is at most the absolute rank of `𝔾`. There are only finitely many irreducible root systems of bounded rank, so the orders of these Weyl groups are bounded. Hence `H_cb^n(G_I; R) = 0` for `n > 0`.

The product `A x G_I` is boundedly acyclic too [FM, Proposition 4.1].

**Step 4. The end.** Since `A x G_I` is boundedly acyclic, the projection `G_S -> L` induces an isomorphism from `H_cb^n(L; R)` to `H_cb^n(G_S; R)` for every `n`, by the Hochschild-Serre spectral sequence [Mo, Propositions 12.2.1 and 12.2.2(ii)]; this is the same argument as at the end of [FM]. The composition `Γ -> G_S -> L` is the inclusion of `Γ` in `L`. So

    H_cb^n(L; R) -> H_cb^n(G_S; R) -> H_b^n(Γ; R)

is the map of the theorem, and both arrows are isomorphisms. ∎

**The groups `GL_d(K)` and `PGL_d(K)` in positive characteristic.** `SL_d(K)` is normal in `GL_d(K)` with an abelian quotient. A group with a boundedly acyclic normal subgroup and an amenable quotient is boundedly acyclic, and so is the quotient of a boundedly acyclic group by an amenable normal subgroup [FM, Proposition 4.1 (i) and (iv)]. This gives `GL_d(K)`, and then `PGL_d(K)`. ∎
