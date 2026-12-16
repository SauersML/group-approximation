---
rg: 2
id: power-quotients-of-virtually-special-groups-proof
kind: route
title: "Small cancellation for the algebra; for the cubulation take the hulls of the axes, whose overlaps are bounded independently of the exponents, and antipodal walls, which are invariant under rotation"
target: power-quotients-of-virtually-special-groups
requires: [cubulations-avoiding-cyclic-subgroups, virtually-special-olshanskii-quotients]
---

**[VS]** is the text `virtually-special-olshanskii-quotients-proof`; its Sections 4 and 5 are used here with the changes that are described below. **[C]** is R. Coulon, *Infinite periodic groups of even exponents*, https://arxiv.org/abs/1810.08372 (version 5), Section 4. Let `N = ⟨⟨h_1^{n_1},...,h_r^{n_r}⟩⟩`. "For large `n`" means: if all `n_i` are larger than a suitable number.

## 1. The algebra

Let `X_0` be the Cayley graph of `G` for a finite generating set, `δ`-hyperbolic with `δ > 0`, `Y_i` the cylinder of `⟨h_i⟩` ([C], Section 2; a neighbourhood of the set of all local quasi-geodesics between the two limit points of `h_i`, for fixed constants). `⟨h_i⟩` acts cocompactly on `Y_i`, and `Stab_G(Y_i) = E(h_i) = ⟨h_i⟩`. If `gY_i` and `Y_j` have a common limit point, then `gh_ig^{-1}` and `h_j` have the same limit points, so `g⟨h_i⟩g^{-1} = E(h_j) = ⟨h_j⟩`, and `i = j`, `g ∈ ⟨h_i⟩`. Let `𝒬 = {(g⟨h_i^{n_i}⟩g^{-1},gY_i) : g ∈ G, 1 ≤ i ≤ r}`; the second entry of a pair determines the first. As `⟨h_i⟩` is cocompact on `Y_i` and the action of `G` is proper, there is a constant `Δ`, which
does not depend on the `n_i`, such that the `5δ`-neighbourhoods of `gY_i` and `g'Y_j` have an intersection of diameter at most `Δ` whenever `gY_i ≠ g'Y_j`. Let `δ_0, Δ_0, δ_1, ρ_0` be the constants of [C], Theorem 4.8, and fix `ρ ≥ ρ_0`. Choose `ε > 0` with `εδ ≤ δ_0`, `εΔ ≤ Δ_0`, and `ε|q^{-1}q'| < ρ/5` for `q, q' ∈ Q`. Let `X_1` be `X_0` with the metric multiplied by `ε`. For large `n` the translation lengths of nontrivial elements of `⟨h_i^{n_i}⟩` on `X_1` are at least `10π sinh ρ`. So Theorem 4.8 applies to `X_1` and
`𝒬`. (The action is gentle since `G` is hyperbolic. Assumption 4.12 there holds, and so does Assumption 4.13: the stabilisers of the apices in `Ḡ` are cyclic of order `n_i`, and if `n_i` is even they contain a central half-turn.) Let `Ẋ` be the cone-off of `X_1`, `𝒱` the set of apices, `X̄ = Ẋ/N`, and `𝒱̄` the image of `𝒱`. Then `X̄` is hyperbolic, and:

(1.1) *The stabiliser in `Ḡ` of the image of the apex over `Y_i` is `⟨h_i⟩/⟨h_i^{n_i}⟩`* (Theorem 4.8 (iii)). So `h̄_i` has order `n_i`, and `N ∩ ⟨h_i⟩ = ⟨h_i^{n_i}⟩`.

(1.2) *For `1 ≠ g ∈ N` and `x ∈ X_1`, `|gx − x| ≥ ρ/5`* (Theorem 4.8 (v), as `x` has distance at least `ρ` from `𝒱`, and `Ẋ` has the smaller metric). So `G -> Ḡ` is injective on `Q`. An element of finite order of `G` moves some point of `X_1` by at most `10εδ < ρ/5`. So `N` is torsion-free.

(1.3) *`Ḡ` is hyperbolic, and its elements of infinite order are loxodromic on `X̄`.* `N` acts freely on `X_1`, and `X_1/N ⊂ X̄` is the Cayley graph of `Ḡ`, with a multiple of its metric. Let `x, y ∈ X_1/N` have distance `ℓ` in `X̄`. A path of length close to `ℓ` consists of parts in `X_1/N` and of parts in cones over images of translates of the `Y_i`. Consider a part of the second kind, of length `s`, with end points `u, v` in the image of `gY_i`. This image has bounded diameter in `X_1/N`, since `⟨h_i^{n_i}⟩` is cocompact on `Y_i`. By [C], Proposition 4.3, if
`s ≤ 1`, then `u` and `v` have distance at most `π sinh(s/2) ≤ 2πs` in `gY_i`, for suitable preimages. So in all cases their distance in `X_1/N` is at most `Cs`, where `C` depends on the `n_i`, but not on `u, v`. Hence the distance of `x`, `y` in `X_1/N` is at most `(C+1)ℓ`. So `X_1/N -> X̄` is a quasi-isometry; it is `Ḡ`-equivariant, and every point of `X̄` is within `ρ` of its image. So `Ḡ` is hyperbolic, and its orbit maps to `X̄` are quasi-isometries.

(1.4) *`Ḡ` is non-elementary*: `𝒱̄` has at least two elements ([C], Lemma 4.26), whose orders are at least 3, so the action on `X̄` is non-elementary ([C], Proposition 4.27).

*Proof of 3.* The groups `Stab(v̄)`, `v̄ ∈ 𝒱̄`, are conjugates of the groups `⟨h̄_i⟩`; they act near `v̄` by rotations, all their nontrivial elements are strict rotations at `v̄` in the sense of [C], and there are no reflections, so no reflection groups. Let `ḡ ≠ 1` have finite order. By [C], Proposition 4.33, there are two cases.

*First case: `⟨ḡ⟩` contains a strict rotation.* Then `ḡ` fixes an apex `v̄`, and `v̄` is the only apex fixed by `⟨ḡ⟩`. So `ḡ` is conjugate to an element of some `⟨h̄_i⟩`, and `C_Ḡ(ḡ)` fixes `v̄`. So `C_Ḡ(ḡ) = Stab(v̄)`.

*Second case: there is `g ∈ G` of finite order with image `ḡ`, and `ḡ` does not fix an apex.* Let `c̄ ∈ C_Ḡ(ḡ)`. If `c̄` has finite order, `⟨ḡ,c̄⟩` is finite. It contains no strict rotation, since otherwise it, and so `ḡ`, would fix an apex. So by Proposition 4.33 it is the isomorphic image of a finite subgroup `⟨g',c'⟩` of `G`, where `g' ↦ ḡ`, `c' ↦ c̄`. By assumption `c' ∈ C_G(g') = ⟨g'⟩`, so `c̄ ∈ ⟨ḡ⟩`. If `c̄` has infinite order, it is loxodromic by (1.3). We apply [C], Proposition 4.30, to the elliptic group `⟨g⟩`, `S_1 = S_2 = {g}` and `c̄`. It gives `h_0 ∈ G` with
`h_0gh_0^{-1} = g`, and `h_0` is loxodromic, since `ḡ` is not contained in a reflection group. But `C_G(g) = ⟨g⟩` is finite, a contradiction. ∎

It remains to show that `Ḡ` is virtually special for large `n`. By Agol's theorem it is enough to find a proper cocompact action on a CAT(0) cube complex.

## 2. The cube complex and the cones

By `cubulations-avoiding-cyclic-subgroups` `G` acts properly and cocompactly on a CAT(0) cube complex `X` such that

- (2.1) no hyperplane stabiliser contains `gh_i^kg^{-1}` with `k ≠ 0`, `g ∈ G`.

We subdivide `X` twice; (2.1) remains true. Then `h_i` has a combinatorial geodesic axis `w̃_i` in `X`, with translation length `τ_i`, an even number; `h_i^k` moves every vertex by at least `|k|τ_i`. Let `Ỹ_i` be the convex hull of `w̃_i`. It is contained in a neighbourhood of `w̃_i` of finite radius ([VS], Section 2), so `⟨h_i⟩` acts cocompactly on it. `G` permutes the family `𝒴 = {gỸ_i : g ∈ G, 1 ≤ i ≤ r}`. As in Section 1, `gỸ_i = g'Ỹ_j` if and only if `i = j` and `g^{-1}g' ∈ ⟨h_i⟩`. So we can define `R_Ỹ = g⟨h_i^{n_i}⟩g^{-1}` for `Ỹ = gỸ_i`. This is a normal subgroup of
`Stab_G(Ỹ) = g⟨h_i⟩g^{-1}`.

(2.2) *There is `D`, independent of the `n_i`, such that `diam(N(U) ∩ Ỹ) ≤ D` for all hyperplanes `U` of `X` and all `Ỹ ∈ 𝒴`, and `diam(Ỹ ∩ Ỹ') ≤ D` for `Ỹ ≠ Ỹ'` in `𝒴`.* We may take `Ỹ = Ỹ_i`. Let `x_0` be a vertex. There is `D_1` such that `Ỹ_i` is in the `D_1`-neighbourhood of `⟨h_i⟩x_0` for all `i`. If `diam(N(U) ∩ Ỹ_i)` is large, then, since `N(U) ∩ Ỹ_i` is convex and contained in a neighbourhood of `w̃_i`, there are `D_2`, independent of `U`, and a long interval of integers `a` such that `h_i^ax_0` is within `D_2` of `U`. So `h_i^{-a}U` is one of the finitely many hyperplanes within `D_2` of `x_0`. If the interval is longer than their number, `h_i^{-a}U = h_i^{-b}U`
for some `a ≠ b`, against (2.1). If `diam(Ỹ_i ∩ gỸ_j)` is large, then there are `D_3` and many pairs `(a,a')` with `d(h_i^ax_0,gh_j^{a'}x_0) ≤ D_3`, and with many different `a`. As the action is proper, `h_i^{-a}gh_j^{a'} = h_i^{-b}gh_j^{b'}` for two of these pairs with `a ≠ b`. So `gh_j^{a'−b'}g^{-1} = h_i^{a−b} ≠ 1`. Hence `g⟨h_j⟩g^{-1} = ⟨h_i⟩`, `i = j`, `g ∈ ⟨h_i⟩`, and `gỸ_j = Ỹ_i`.

Let `Y_Ỹ = R_Ỹ\Ỹ`. It is compact, and for `Ỹ = gỸ_i` it deformation retracts to a closed geodesic with `n_iτ_i` edges, `sys(Y_Ỹ) = n_iτ_i`. Let the `n_i` be so large that Section 1 applies and that `D < αn_iτ_i` for all `i` and some `α < 1/20`. This remains true if `X` is subdivided further, with the same `α`, as at the end of Section 3 of [VS]. As in [VS], (3.3): each hyperplane of `Ỹ_i` is crossed by `w̃_i` exactly once, the hyperplanes of the cones have embedded carriers of diameter less than `αn_iτ_i`, and contractible complements.

## 3. The cubical presentations and the action

Let `L` be a torsion-free subgroup of `G` that contains `N` and such that `L/N` is torsion-free. (We need `L = N` and `L/N ≅ Z`.) Then for `Ỹ = gỸ_i`

(3.1) `Stab_L(Ỹ) = R_Ỹ`. Indeed `Stab_L(Ỹ) = L ∩ g⟨h_i⟩g^{-1}` contains `R_Ỹ = N ∩ g⟨h_i⟩g^{-1}` (by (1.1)) with finite index, and the quotient embeds in the torsion-free group `L/N`.

With (3.1) in place of (2.5) there, Section 4 of [VS] applies to `X_L^* = ⟨L\X | Y_Ỹ : Ỹ ∈ L\𝒴⟩`:

- `π_1X_L^* = L/N`, and the universal cover is `𝔼 = X_N^*` for all `L`, with the action of `Ḡ`: in the covering that belongs to `N`, the cone on `Y_Ỹ` has one preimage for each element of `N\LỸ`.
- *Walls.* The hyperplanes of `⟨h_i^{n_i}⟩\Ỹ_i` are dual to the `n_iτ_i` edges of the closed geodesic `⟨h_i^{n_i}⟩\w̃_i`, one for each edge. A wall is the pair of hyperplanes dual to two antipodal edges; `n_iτ_i` is even. `Stab_G(Ỹ_i) = ⟨h_i⟩` preserves `w̃_i` and acts on the closed geodesic by rotations, so it preserves the set of walls. (In [VS] this group acts trivially on the cone.) So by translation with `g ∈ G` we get a structure on all cones that is invariant under `G`. By (3.1) `Aut(Y_Ỹ -> L\X)` is trivial.
- Pieces are intersections `Ỹ ∩ Ỹ'` with `Ỹ ≠ Ỹ'`, and `Ỹ ∩ N(U)` with `U ∩ Ỹ = ∅`; by (2.2) their diameters are at most `D < α sys(Y_Ỹ)`. So (4.3) of [VS] holds: `X_L^*` satisfies the hypotheses of Theorem 3.8 of Futer–Wise and the condition `B(8)`.

So `𝔼` has a wall structure that is invariant under `Ḡ`, and for all these `L` the group `L/N` acts with torsion stabilisers on the dual cube complex. `Ḡ` acts properly and cocompactly on `𝔼_0 = N\X`, and the stabilisers of the cones in `Ḡ` are finite. The stabiliser of a wall may contain elements that exchange its two sides, for example `h̄_i^{n_i/2}` for even `n_i`; the definition of Hruska–Wise that is used in Section 5 of [VS] allows this. Section 5 of [VS] uses only these facts, that `Ḡ` is hyperbolic, and that the preimage `L` of an infinite cyclic subgroup of `Ḡ` is torsion-free, which is true because `N` is. So it gives a proper cocompact action of `Ḡ` on a CAT(0) cube complex. ∎
