---
rg: 2
id: simple-torsion-groups-have-every-l2-betti-number-proof
kind: route
title: Add relations h^m = 1 with h in a coset of the normal closure of g and m prime to the order of a generator; the quotients stay cubulated for every large m, so the value can still be steered exactly
target: simple-torsion-groups-have-every-l2-betti-number
requires:
  - torsion-groups-have-every-first-l2-betti-number
  - every-large-power-keeps-cubulated-groups-cubulated
---

**Conventions.** [T] is the page `torsion-groups-have-every-first-l2-betti-number-proof`, [P] is the claim `every-large-power-keeps-cubulated-groups-cubulated`. `β(G)` is the first L2-Betti number. Marked groups and their convergence are as in [T]. `𝒱` is the class of marked groups that are hyperbolic, virtually special, not virtually cyclic, and without nontrivial finite normal subgroup. *Virtually special* means: a subgroup of finite index is the fundamental group of a compact special cube complex. For an element `t` of infinite order in a hyperbolic group, `E(t)` is the maximal virtually cyclic subgroup that contains `t`, and `t^(±∞)` are its fixed points on the boundary. Two elements of infinite order are *commensurable* if some conjugate of a nontrivial power of one is a nontrivial power of the other. If `a` and `c` are not commensurable, no translate of `a^(+∞)` or `a^(-∞)` equals `c^(+∞)` or `c^(-∞)`. `⟨⟨g⟩⟩` is the normal closure.

## Step 1. The group itself acts on a cube complex

**Lemma 1.** Let `K ∈ 𝒱`. Then `K` acts properly and cocompactly on a CAT(0) cube complex `X` such that the stabilizer of every hyperplane has infinite index in `K`.

*Proof.* A subgroup `K_0` of finite index acts properly and cocompactly on a CAT(0) cube complex `X_0`, and `∂K = ∂K_0 = ∂X_0`. Let `u ≠ v` be points of `∂K`, and let `α` be a geodesic line in the 1-skeleton of `X_0` that joins them. Suppose that a hyperplane `U` crosses `α` at the edge number `i`, and that `v` lies in the limit set `∂U` of the carrier of `U`. The carrier is convex, so `α` stays within a constant distance of it from the edge number `i` on. Only boundedly many hyperplanes come within this distance of one point. So only boundedly many `U` that cross `α` have `v ∈ ∂U`, and the same for `u`.
As `α` crosses infinitely many hyperplanes, one of them, `U`, has `u, v ∉ ∂U`. Let `U^+` and `U^-` be its half spaces. They are convex, and `∂U^+ ∩ ∂U^- = ∂U`. So `∂K \ ∂U` is the disjoint union of two open sets, one contains `u` and the other `v`. Let `H` be the stabilizer of `U` in `K_0`. It acts cocompactly on the carrier. So it is quasiconvex with limit set `∂U`. It is a codimension-1 subgroup of `K`: every neighbourhood of the carrier separates the two ends of `α`, and each end leaves every neighbourhood of the carrier, as `u, v ∉ ∂U`.
So for all `u ≠ v` there is a quasiconvex codimension-1 subgroup `H` of `K` such that `u` and `v` lie in different components of `∂K \ ∂H`. By the theorem of Bergeron and Wise (arXiv:0908.3609, Theorem 1.4) there are finitely many quasiconvex codimension-1 subgroups `H_1, ..., H_k` of `K` such that `K` acts properly and cocompactly on the dual CAT(0) cube complex `X`. For every large `r` the components of the complement of `N_r(H)` that contain the two ends of `α` are different, since each lies on one side of `U`. So the walls in the proof of loc. cit. separate `u` from `v`, also when `∂K` is not connected.

*Stabilizers.* The hyperplanes of `X` belong to the translates of finitely many walls. The wall of `H_i` is `{A, K \ A}`, with `A` a component of `K \ N_r(H_i)` in the Cayley graph of `K`. An element that preserves `A` preserves its frontier, which is not empty and lies in `N_(r+1)(H_i)`. So a subgroup of index at most 2 in the stabilizer of the wall lies in finitely many cosets `H_i b`. If the stabilizer had finite index in `K`, so would `H_i`. But codimension-1 subgroups have infinite index. (One often reads that the stabilizer of a hyperplane is commensurable with a conjugate of some `H_i`. With these walls it can be much smaller, when the complement has infinitely many components. We need only infinite index, which has the short proof just given.) ∎

In the following `X` is as in Lemma 1. We use the 1-skeleton of `X`, with base point `x_0`, and write `g` also for the point `gx_0`. `X` is hyperbolic. For a hyperplane `U` let `N(U)` be its carrier. It is convex, the stabilizer `K_U` of `U` acts cocompactly on it, and `∂U ⊂ ∂K` is the limit set of `N(U)` and of `K_U`. There is a constant `D` such that every geodesic line whose two ends lie in `∂U` stays in the `D`-neighbourhood of `N(U)`, for every `U`.

**Lemma 2.** Let `t ∈ K` have infinite order. Then `t^(+∞) ∈ ∂U` if and only if `t^j U = U` for some `j ≠ 0`.

*Proof.* If `t^j U = U`, then `N(U)` is invariant under `t^j`, so `t^(±∞) ∈ ∂U`. Conversely let `t^(+∞) ∈ ∂U`. Then the points `t^i`, `i ≥ 0`, have bounded distance from `N(U)`. So all `t^(-i)U` pass within a bounded distance of the base point, and two of them are equal. ∎

**Lemma 3.** `∂U` has empty interior in `∂K`.

*Proof.* Suppose that `∂U` contains a nonempty open set `O`. The pairs `(t^(-∞), t^(+∞))` are dense in `∂K × ∂K`, so there is `t` with both fixed points in `O`. By Lemma 2 a power `t^j`, `j > 0`, stabilizes `U`. The sets `t^(ij) O`, `i ≥ 1`, lie in `∂U` and cover `∂K \ {t^(+∞)}`, because `O` is a neighbourhood of `t^(-∞)`. So `∂U = ∂K`. Then every point of `X` has bounded distance from `N(U)`, so `K_U` acts cocompactly on `X` and has finite index in `K`. This contradicts Lemma 1. ∎

## Step 2. A good element in every coset

**Lemma 4.** Let `K ∈ 𝒱`, `X` as in Lemma 1, `1 ≠ g ∈ K` and `s ∈ K`. The coset `s⟨⟨g⟩⟩` contains an element `h` of infinite order with `E(h) = ⟨h⟩` such that no `h^j`, `j ≠ 0`, stabilizes a hyperplane of `X`.

Without the condition on hyperplanes this is Proposition 3.4 of Osin and Thom (arXiv:1108.2411).

*Proof.* Let `N = ⟨⟨g⟩⟩`. As `K` has no nontrivial finite normal subgroup, `N` is infinite. Its limit set is closed, not empty and `K`-invariant, so it is `∂K`. So `N` is not virtually cyclic, and the pairs of fixed points of elements of infinite order of `N` are dense in `∂K × ∂K`. (Fixed points of such elements are dense in the limit set. If `p, q ∈ N` have infinite order and no common fixed point, then for large `i` the element `p^i q^(-i)` has its attracting fixed point near `p^(+∞)` and its repelling one near `q^(+∞)`.)

*The element `c`.* By Lemma 3 and Baire's theorem there is a point `ξ ∈ ∂K` that lies in no `∂U`; there are only countably many hyperplanes. Let `η ≠ ξ` be another point of `∂K` and `α` a geodesic line from `η` to `ξ`. Let `δ` be the hyperbolicity constant of `X`. *Some finite segment `σ` of `α` lies in no `(D + 10δ)`-neighbourhood of a carrier `N(U)`.* Otherwise there are hyperplanes `U_i` such that the segment from `α(0)` to `α(i)` lies in this neighbourhood of `N(U_i)`. Only finitely many hyperplanes come near `α(0)`. So one `U` occurs for infinitely many `i`, and `ξ ∈ ∂U`, a contradiction.
Choose `c ∈ N` of infinite order with `c^(-∞)` so close to `η` and `c^(+∞)` so close to `ξ` that `σ` lies in the `10δ`-neighbourhood of every geodesic line from `c^(-∞)` to `c^(+∞)`. If `c^j U = U` with `j ≠ 0`, this line lies in the `D`-neighbourhood of `N(U)`, and `σ` in the `(D + 10δ)`-neighbourhood, which is excluded. So no nontrivial power of `c` stabilizes a hyperplane.

*The element `a`.* The maximal finite subgroup of `K` that is normalized by `N` is unique, so it is normal in `K`, and so it is trivial. By Olshanskii (*On residualing homomorphisms and G-subgroups of hyperbolic groups*, Internat. J. Algebra Comput. 3, 1993, Lemma 3.8) `N` contains infinitely many pairwise non-commensurable elements `a_i` of infinite order with `E(a_i) = ⟨a_i⟩`. At most one of them is commensurable with `c`. Let `a` be another one.

*The element `h`.* Let `h = s a^n c^n` with `n` large. It lies in `sN`. "Constant" means: independent of `n`. Consider the points

    ..., s, s a^n, h s, h s a^n, h² s, h² s a^n, ...

and join consecutive points by geodesics. The segment `A_i` from `h^i s` to `h^i s a^n` lies within a constant distance of the coset `h^i s ⟨a⟩`. The segment `C_i` from `h^i s a^n` to `h^(i+1) s = h^i s a^n c^n s` lies within a constant distance of the coset `h^i s a^n ⟨c⟩`. The lengths of the segments grow linearly in `n`. The Gromov products at the break points are bounded by a constant: up to a constant error they are `(a^(-n) | c^n)` and `(c^(-n) | s a^n)`, taken at `1`, and `a^(-∞) ≠ c^(+∞)`, `c^(-∞) ≠ s a^(+∞)`, since `a` and `c` are not commensurable. So for large `n` this broken line `ℓ` is a quasigeodesic line with constant parameters. It is invariant under `h`, so `h` has infinite order and `ℓ` joins `h^(-∞)` to `h^(+∞)`.

*Overlaps.* For every `r` there is `D(r)` such that the `r`-neighbourhoods of two different cosets `p⟨a⟩ ≠ p'⟨a⟩`, or of two cosets `p⟨a⟩` and `p'⟨c⟩`, meet in a set of diameter at most `D(r)`. Otherwise, after translation and a limit, there are two such cosets with the same end points at infinity. In the first case `p^(-1)p' ∈ E(a) = ⟨a⟩` and the cosets are equal. In the second `a` and `c` are commensurable.

*No power stabilizes a hyperplane.* Assume that for infinitely many `n` some `h^j U = U` with `j ≠ 0`. Then `ℓ` stays within a constant distance of `N(U)`, and so does its segment `C_0`. So a segment of the coset `⟨c⟩` around `1` whose length tends to infinity with `n` stays within a constant distance of the carrier of a translate `U_n` of `U`. Only finitely many hyperplanes come near `1`. So one hyperplane `U'` is within a constant distance of all of `⟨c⟩`, and `c^(+∞) ∈ ∂U'`. By Lemma 2 a power of `c` stabilizes `U'`, a contradiction.

*`E(h) = ⟨h⟩`.* Let `e ∈ E(h)`. Then `eℓ` and `ℓ` have the same two end points, so each lies in a constant neighbourhood of the other. So `eA_0` lies within a constant distance of a part `ℓ'` of `ℓ` whose length is at least a constant times `n`. If `ℓ'` contains one of the segments `A_i`, `C_i` completely, we choose this segment; otherwise `ℓ'` lies in at most two consecutive segments, and we choose the longer part. So a part of some `A_i` or `C_i`, of length at least a constant times `n`, lies within a constant distance of `eA_0`, and so of the coset `e s⟨a⟩`. For large `n` this is more than the overlaps allow, unless the segment is an `A_i` and `h^i s⟨a⟩ = e s⟨a⟩`.
So `e' = h^(-i) e` lies in `s⟨a⟩s^(-1)`. If `e' ≠ 1`, it has infinite order, and `e' ∈ E(h)`; so `h^(±∞)` are the two end points of the coset `s⟨a⟩`. Then `C_0` lies within a constant distance of `s⟨a⟩` and of a coset of `⟨c⟩`, which is impossible for large `n`. So `e' = 1` and `e = h^i`. ∎

## Step 3. A generator becomes a product of conjugates of `g`

**Proposition 5.** Let `K ∈ 𝒱`, let `1 ≠ g ∈ K`, let `s ∈ K` have finite order, let `𝒜 ⊆ K` be finite, and let `0 < η < β(K)`. There is a quotient `K'` of `K` in `𝒱` such that `K -> K'` is injective on `𝒜`, `β(K') > β(K) - η`, and the image of `s` lies in the normal closure of the image of `g`.

*Proof.* Let `X` be as in Lemma 1 and `h ∈ s⟨⟨g⟩⟩` as in Lemma 4. Let `o` be the order of `s`. For `m ≥ 1` let `K_m = K/⟨⟨h^m⟩⟩`.

*Residually finite.* By [P] the group `K_m` is hyperbolic and acts properly and cocompactly on a CAT(0) cube complex, for every large `m`. By Agol's theorem (arXiv:1204.2810) it is virtually special, so residually finite.

*Filling.* As `E(h) = ⟨h⟩`, `K` is hyperbolic relative to `{⟨h⟩}` ([T], (I2)), and `⟨h⟩ ≠ K`. The subgroups `⟨h^m⟩` avoid any given finite set of nontrivial elements when `m` is large. By the first part of Lemma 5 of [T], for every large `m` the group `K_m` is infinite and has no nontrivial finite normal subgroup, `h` has order exactly `m` in `K_m`, and `K -> K_m` is injective on `𝒜`. As `𝒜` was arbitrary, `K_m -> K` as marked groups when `m -> ∞`.

*The value.* `K` is finitely presented. So by Lemma 1(c) of [T] `liminf (β(K_m) + 1/m) ≥ β(K)`, and `β(K_m) > β(K) - η > 0` for large `m`. So `K_m` is not virtually cyclic, and `K_m ∈ 𝒱`.

*The generator.* Choose `m` large and prime to `o`, and put `K' = K_m`. In `K'/⟨⟨g⟩⟩` the images of `h` and `s` are equal. So the image of `s` satisfies `s^m = 1` and `s^o = 1`, and it is trivial. ∎

## Step 4. The theorem

Let `0 ≤ x < d - 1`. Let `f_1, f_2, ...` be a list of elements of the free group `F_d` that begins with the generators `s_1, ..., s_d` and contains every element of `F_d` infinitely often. As in Step 6 of [T] we construct quotients `F_d = K_0 -> K_1 -> K_2 -> ...` in `𝒱` with `x < β(K_m) ≤ x + 2^(-m)` for `m ≥ 1`, and finite sets `𝒜_m ⊆ K_m` such that every infinite quotient of `K_m` that is injective on `𝒜_m` has `β < β(K_m) + 2^(-m)`. `𝒜_m` contains the images of `𝒜_0, ..., 𝒜_(m-1)`, and all later maps are injective on `𝒜_m`.

The step from `K_m` to `K_(m+1)` has three parts. All maps in it are injective on the images of `𝒜_m`.

- *Torsion.* As in [T]: a quotient `K'` of `K_m` in `𝒱` with `β(K') > x` in which the image of `f_(m+1)` has finite order.
- *Simplicity.* If `m < d`, or if the image of `f_(m+1)` in `K'` is trivial, put `K'' = K'`. Otherwise all generators have finite order in `K'`, since `m ≥ d`. Apply Proposition 5 to `K'` with `g` the image of `f_(m+1)` and `s = s_1`; apply it to the result with `s = s_2`, and so on up to `s_d`. Always take `𝒜` to contain the images of `𝒜_m`, `1` and `f_(m+1)`, and `η` so small that the value stays above `x`; this is possible since `x ≥ 0`. In this way `f_(m+1)` stays nontrivial. In the resulting group `K'' ∈ 𝒱` we have `β(K'') > x`, and all generators lie in the normal closure of `f_(m+1)`.
- *Descent.* As in [T], applied to `K''`: a quotient `K_(m+1)` of `K''` in `𝒱` with `x < β(K_(m+1)) ≤ x + 2^(-m-1)`.

Let `T` be the direct limit of the `K_m`. As in [T], `T` is an infinite torsion group with `d` generators, and `β(T) = x`: Lemma 1(b) of [T] gives `β(T) ≥ limsup β(K_m) ≥ x`, and the sets `𝒜_m` give `β(T) ≤ x + 2^(1-m)` for all `m`.

*`T` is simple.* Let `1 ≠ t ∈ T`. There is `m ≥ d` such that `f_(m+1)` represents `t`. Its image in every `K_j` is nontrivial, so also its image in the group `K'` of the step from `K_m` to `K_(m+1)`. So all generators lie in the normal closure of `f_(m+1)` in `K''`, and in every quotient of `K''`. So `t` normally generates `T`.

*`T` is not finitely presented.* Otherwise `T = K_m` for large `m`. But an infinite hyperbolic group contains elements of infinite order. ∎

## Step 5. The Corollary

By Step 7 of [T], a group with `d` generators that is not free on them has `β < d - 1`. Free groups of rank `d ≥ 2` are not simple. This gives 1; for the last sentence take `d > x + 1`. If `T` were generated by `d' < d` elements, then `d' ≥ 2`, since `T` is infinite, torsion and so not cyclic, and `T` is not free. So `x = β(T) < d' - 1 ≤ d - 2`. This gives 2. For 3 take the groups `T` for `x ∈ [0, d-1)`; orbit equivalent free p.m.p. actions force equal values of `β` (Gaboriau, Publ. Math. IHÉS 95, 2002). ∎
