---
rg: 2
id: torsion-limits-of-hyperbolic-groups-can-be-tiled-proof
kind: route
title: Kill long powers one after the other, with errors small against all tiles chosen before
target: torsion-limits-of-hyperbolic-groups-can-be-tiled
requires: [peelable-tiles-survive-random-sections, hyperbolic-groups-have-peelable-tiles, long-power-quotients-have-random-sections]
---
Call a group *good* if it is hyperbolic, not virtually cyclic, and has no nontrivial finite normal subgroup. For an element v of infinite order in a hyperbolic group let E(v) be the maximal virtually cyclic subgroup that contains v.

## A lemma for finite quotients

**Lemma.** Let H be good and φ : H → Φ a nontrivial homomorphism to a finite group. Then there is v in H of infinite order with E(v) = ⟨v⟩ and φ(v) ≠ 1.

*Proof.* There is g of infinite order with E(g) = ⟨g⟩ (Arzhantseva, Minasyan and Osin, [arXiv math/0601590](https://arxiv.org/abs/math/0601590), Lemma 3.8). If φ(g) ≠ 1, take v = g. Otherwise let y in H with φ(y) ≠ 1. Then y does not lie in ⟨g⟩. Put v = yg^m with m large. We have φ(v) = φ(y) ≠ 1, and v has infinite order for large m, for example by what follows.

We use the exact projections of Section 0 of `long-power-quotients-have-random-sections-proof`, for the family 𝒴 of cosets h⟨g⟩. Here all of H preserves the orientations, so positions satisfy pos_{hY}(ha) = h pos_Y(a) for all h in H, and (a), (b) hold with a constant θ that does not depend on m. (The constant there is independent of the choice of orientations. The order in Section 1 there uses only (a) and the triangle inequality, so it is available here, where no power has been killed.) Let D_1 be the maximum of θ and of all d_Y(⟨g⟩, y⟨g⟩), where Y runs through the other cosets; it is finite by (b).

Let C_i = v^i y⟨g⟩ for i in ℤ. Since v⁻¹y = g^{−m}, we have C_{−1} = ⟨g⟩, and C_i = v^{i+1}⟨g⟩. *The distance d_{C_i}(C_{i−1}, C_{i+1}) is at least m − D_2 for a constant D_2 that does not depend on m or i.* It is enough to take i = −1. C_{−2} = v⁻¹⟨g⟩ = g^{−m}y⁻¹⟨g⟩ and C_0 = y⟨g⟩. The position of g^{−m}y⁻¹⟨g⟩ on ⟨g⟩ is the position of y⁻¹⟨g⟩, moved by −m. So the distance is at least m − d_{⟨g⟩}(y⁻¹⟨g⟩, y⟨g⟩).

*Positions along the sequence.* Let m > D_2 + 10D_1. For i < j the cosets C_i and C_j are different; pos_{C_i}(C_j) = pos_{C_i}(C_{i+1}) and pos_{C_j}(C_i) = pos_{C_j}(C_{j−1}). We prove the second equality, and C_i ≠ C_j, by induction on j − i; the first one is symmetric. For j = i + 1 we only have to note that y ∉ ⟨g⟩. If it holds for i < j, then d_{C_j}(C_i, C_{j+1}) = d_{C_j}(C_{j−1}, C_{j+1}) > θ. So C_i ≠ C_{j+1}, since d_{C_j}(C_i, C_i) = 0, and by (a) pos_{C_{j+1}}(C_i) = pos_{C_{j+1}}(C_j).

In particular v^i C_0 = C_i ≠ C_0 for i ≠ 0, so v has infinite order.

Now let s lie in E(v). Then sv^p s⁻¹ = v^{±p} for some p ≥ 1. *We claim that Y := sC_0 is one of the C_i.* Suppose not. For L ≥ 1 we have d_Y(sC_{−pL}, sC_{pL}) = d_{C_0}(C_{−1}, C_1) ≥ m − D_2. And sC_{±pL} = v^{±'pL}sC_0, with the same or the opposite sign, while C_{±'pL} = v^{±'pL}C_0. For an integer J, d_Y(v^J sC_0, v^J C_0) = d_{v^{−J}Y}(sC_0, C_0). The cosets v^{−J}Y are different for different J: if v^J fixes Y = sC_0 with J ≠ 0, then s⁻¹v^{pJ}s = v^{±pJ} fixes C_0, which is false. So by (b) this distance is at most θ for all but finitely many J. Hence for large L

d_Y(C_{−pL}, C_{pL}) ≥ m − D_2 − 2θ > 2θ.

The same holds for C_i with |i| < pL in the place of Y, by the positions above. So by Section 1 of the quoted proof Y and these C_i are ordered with respect to a = C_{−pL}, b = C_{pL}, and C_i is before C_{i+1}. So there is i with −pL ≤ i < pL such that Y comes after C_i, or i = −pL, and Y comes before C_{i+1}, or i + 1 = pL. In all cases pos_Y(C_i) = pos_Y(C_{−pL}) and pos_Y(C_{i+1}) = pos_Y(C_{pL}). So d_Y(C_i, C_{i+1}) ≥ m − D_2 − 2θ. But d_Y(C_i, C_{i+1}) = d_{Y'}(⟨g⟩, y⟨g⟩) ≤ D_1 for Y' = v^{−i−1}Y. This is a contradiction.

So sC_0 = C_i for some i, and s' = v^{−i}s stabilizes C_0 = y⟨g⟩. So s' = yg^l y⁻¹ for some l. If l ≠ 0, then s' is an element of infinite order in the virtually cyclic group E(v), so some nonzero power of v is a power of s' and fixes C_0, which is false. So s' = 1 and s = v^i. ∎

## The sequence

Fix a finite symmetric generating set A of G_0; we use its images in all quotients. Let w_1, w_2, … be a list of all elements of G_0, and φ_1, φ_2, … a list of all nontrivial homomorphisms from G_0 to finite groups, up to isomorphism of the image. We construct good groups G_j and surjections G_j → G_{j+1}. In each G_j we also fix a peelable tile. Let F_j be the ball of radius j in G_j. By `hyperbolic-groups-have-peelable-tiles` there are Z_j ⊂ G_j and κ_j > 0 such that (F_j, Z_j) is κ_j-peelable. Let T_j = F_j ∪ Z_j, and β_j = κ_j / Σ|q|, where the sum is over the finitely many elements q ≠ 1 of the sets Q_i for (F_j, Z_j).

Let G_j be given, with β_0, …, β_j.

*If j = 2i − 1 is odd*, consider the image v of w_i in G_j. If v has finite order, let G_{j+1} = G_j. If v has infinite order, let x be a power of v that generates a normal subgroup of E(v), and let G_{j+1} be the quotient of G_j by the normal closure of xⁿ, with n large. Then the image of w_i in G_{j+1} has finite order.

*If j = 2i is even and positive*, and φ_i factors through a homomorphism φ : G_j → Φ, take v as in the Lemma, x = v and n ≡ 1 modulo the order of Φ, again large. Then φ(xⁿ) = φ(v) ≠ 1. So φ_i does not factor through the quotient G_{j+1} of G_j by the normal closure of xⁿ. In all other cases let G_{j+1} = G_j.

In each case we take n so large that, by `long-power-quotients-have-random-sections`, G_{j+1} is good and G_j → G_{j+1} has a random section with error η_j < 2^{−j−2} min{β_0, …, β_j}. (If G_{j+1} = G_j, then η_j = 0.)

Let G be the direct limit.

*Torsion, no finite quotients.* Every element of G is the image of some w_i, so it has finite order. A nontrivial homomorphism from G to a finite group would give some φ_i that factors through all G_j, but φ_i does not factor through G_{2i+1}.

*G is infinite.* If G were finite, it would be finitely presented. Then the finitely many relations of G hold in some G_j, and G = G_j. But G_j is infinite.

*Tiles.* Let F ⊂ G be finite. There is j such that F lies in the image of F_j. For J > j the map G_j → G_J has a random section with error at most η_j + … + η_{J−1} < β_j, by part 3 of `peelable-tiles-survive-random-sections`. So by part 2 the image of T_j in G_J is a tile of G_J. Let T be the image of T_j in G. It contains F. Let R ≥ 1. For large J the map G_J → G is injective on the ball of radius R + 2r, where T_j has word length at most r, because the finitely many elements of G_0 of length at most 2R + 4r that become trivial in G are trivial in G_J for large J. In G_J the translates of the tile that meet the ball of radius R lie in this larger ball. So in G the ball of radius R is covered by disjoint translates of T. By compactness, as in part 1 of `peelable-tiles-survive-random-sections`, T is a tile of G. ∎

*Elements of large order.* This is not needed for the theorem. Suppose that k ≠ 1 in G_j becomes trivial in G_J, and let s be the random section with error η < β_j. Then s(1) ≠ s(1)k always, so somewhere along a word for k the section makes an error, and |k|η ≥ 1. The ball F_j contains 1. So z_1⁻¹ lies in Q_1, for the first element z_1 of Z_j, so β_j ≤ 1/|z_1|. Our choice of errors gives η < 2^{−j−1}β_j, so |k| > 2^{j+1}|z_1|. The element z_1 has infinite order in G_j, because it is made as a conjugate of a power of an element of infinite order in `hyperbolic-groups-have-peelable-tiles-proof`. So its image in G has order at least 2^{j+1}. ∎
