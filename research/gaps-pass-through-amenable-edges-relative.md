---
rg: 2
id: gaps-pass-through-amenable-edges-relative
kind: claim
title: Gaps of simplicial volume pass to graphs of groups with amenable edges if the vertex groups have them relative to the edges
---
**Setting.** Let Γ be the fundamental group of a finite graph of groups with countable vertex groups G_v and amenable edge groups G_e, and let d ≥ 2. For a vertex v let ∂_v be the family of the edge groups at v, embedded in G_v; a loop at v counts twice. All cohomology is with real coefficients unless ℚ is written. Let B^d(Γ) ⊂ H^d(Γ) be the space of bounded classes, and B^d(G_v, ∂_v) ⊂ H^d(G_v, ∂_v) the space of the relative classes that have a bounded relative cocycle. A subspace of such a cohomology group is *rational* if its rational elements span it over ℝ.

**Why one asks.** For d ≥ 4 and a group Γ of type FH_d (finitely presented, with H_d(Γ) of finite dimension), C. Löh proved in *The spectrum of simplicial volume with fixed fundamental group*, Geometriae Dedicata 217 (2023), [arXiv 2205.14877](https://arxiv.org/abs/2205.14877), Theorem 1.7: B^d(Γ) is rational if and only if the simplicial volumes of the closed oriented connected d-manifolds with fundamental group Γ have a gap at zero. Then Γ is said to be in Gap(d).

**Statement.**

1. *(Formula.)* There is a linear map Φ : ⊕_v H^d(G_v, ∂_v) → H^d(Γ), defined over ℚ, that depends only on the graph of groups, with B^d(Γ) = Φ(⊕_v B^d(G_v, ∂_v)).
2. *(Relative gaps are enough.)* If B^d(G_v, ∂_v) is rational for every v, then B^d(Γ) is rational. So if d ≥ 4 and Γ is of type FH_d, then Γ is in Gap(d).
3. *(When the condition holds.)* B^d(G_v, ∂_v) is rational in each of these cases:
   - B^d(G_v) is rational, and the restriction H^{d−1}(G_v) → ⊕ H^{d−1}(G_e), over the edge ends at v, is onto. This is so if B^d(G_v) is rational and H_{d−1}(G_e; ℝ) = 0 for all edges at v, for example if they have rational cohomological dimension at most d − 2;
   - H^d_b(G_v) = 0, for example if G_v is amenable;
   - G_v is finitely generated and hyperbolic relative to a finite family of finitely generated amenable subgroups, and every edge group at v is conjugate in G_v into one of them. For example G_v is the fundamental group of a complete hyperbolic manifold of finite volume, and the edge groups at v lie in its cusp groups.
4. *(Doubles.)* Let L be countable, T an amenable subgroup and D = L *_T L the double. Then B^d(D) is rational if and only if B^d(L, T) is rational.
5. *(The absolute condition is not enough for d = 2 and d = 3.)* There are a finitely presented group L and a subgroup T ≅ ℤ² such that B^d(L) is rational and B^d(L *_T L) is not, for d = 2 and, with another L, for d = 3.

**Relation to a printed lemma.** Lemma 4.2 of Löh's paper says for d ≥ 4: if all G_v are in Gap(d), all G_e are amenable and Γ is of type FH_d, then Γ is in Gap(d). By parts 2 and 3 this is true when H_{d−1}(G_e; ℝ) = 0 for all edges, so for instance for finite or cyclic edge groups and for ℤᵏ with k ≤ d − 2. In general we could not follow the last step of the printed proof: it concludes that B^d(Γ) is rational because its image in ⊕ H^d(G_v) and the kernel of this restriction are rational. The other steps we could follow. By part 5 there is no such step in degrees two and three. Part 2 is the version that we use and prove. We do not know whether the last step can be completed for all d ≥ 4. No human expert has looked at this reading.

**Idea.** An amenable group has no bounded cohomology in positive degrees. So a bounded class on G_v has a well-defined relative class: on each edge group it is the coboundary of a bounded cochain, and this cochain is unique up to coboundaries. The relative class can take irrational values on chains whose boundary lies in the edge groups, even if all values on closed cycles of G_v are rational. In Γ such chains from different vertex groups are glued to closed cycles. So one has to look at the relative classes from the beginning.

## Attempts: does the absolute condition suffice for d ≥ 4? (2026-12-16, open)

By part 4 a counterexample that is a double is the same as this: a group L of type FH_d with B^d(L) rational and an amenable subgroup T such that L *_T L is of type FH_d and B^d(L, T) is not rational. By part 3 then H_{d−1}(T; ℝ) ≠ 0. We tried two ways to get one from the examples in degrees two and three.

- **Products of classes with rational images do not help.** *Let α be in H_bⁱ(L) and β in H_b^{d−i}(L), with i ≥ 2 and d − i ≥ 1. If the images of α and β in H*(L; ℝ) are rational, then the relative class of α ∪ β in H^d(L, T) is rational. If the image of α is zero, then this relative class is zero.* Proof: α comes from a unique class α′ in H_bⁱ(L, T), and α′ ∪ β is the class in H_b^d(L, T) that comes from α ∪ β. The image of α in Hⁱ(L) is rational and restricts to 0 on T, so it has a rational lift a_0 in Hⁱ(L, T); take a_0 = 0 if it is zero. The image of α′ in Hⁱ(L, T) is a_0 + ∂p with p in H^{i−1}(T). So the relative class of α ∪ β is a_0 ∪ β ± ∂(p ∪ β|_T), and β|_T = 0, since β is bounded and T is amenable. ∎ In degree two the irrational values come from a class α whose image is zero, the coboundary of the translation number. Its products with other bounded classes give nothing.
- **Suspensions.** The example in degree three (`bounded-classes-of-degree-three-not-rational`) is a suspension of the example in degree two: L = B *_Λ B, where H³_b(B; ℝ) = 0, the rational homology of B vanishes in degrees two and three, and Λ ∩ bΛb⁻¹ is amenable for every b in B outside Λ. For degree four one needs a group B′ that contains this L in the same way, with H⁴_b(B′; ℝ) = 0 and no rational homology in degrees three and four. The arithmetic groups B′ that we thought of do not contain L in an evident way, and for them we also do not know the bounded cohomology in degree four. We did not find such a B′. The general form of this suspension is `almost-malnormal-amalgams-suspend-bounded-classes`.

**Search for earlier answers (2026-12-16).** Five short web searches by the author and the referee, the titles of the papers that cite Franceschini's paper (used in the proof) according to Semantic Scholar, and the text of Löh's paper and of the paper of Bucher and others. For the papers that cite Löh's paper see `simplicial-volumes-of-one-group-accumulate-at-zero`. MathSciNet and zbMATH were not searched for this statement. We found no earlier version of parts 1 to 4 and no remark on this step.
