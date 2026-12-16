---
rg: 2
id: gaps-pass-through-amenable-edges-relative-proof
kind: route
title: Cut the graph of spaces along the amenable edges and compute with relative classes
target: gaps-pass-through-amenable-edges-relative
requires: [simplicial-volumes-of-one-group-accumulate-at-zero, bounded-classes-of-degree-three-not-rational]
---
Coefficients are real unless ℚ is written. H_b denotes bounded cohomology, and c the comparison map to ordinary cohomology.

**Spaces.** Take countable CW-complexes K_v and K_e that are classifying spaces of the vertex groups and the edge groups, and let X be the graph of spaces: the union of the K_v and the cylinders K_e × [0, 1], glued along maps that induce the inclusions of the edge groups. X is a classifying space of Γ. Let Y ⊂ X be the union of the middle levels K_e × {1/2}. Cutting X along Y gives pieces X_v, where X_v is K_v with half cylinders attached. X_v is homotopy equivalent to K_v, and ∂X_v is the disjoint union of one copy of K_e for each edge end at v. So H^d(G_v, ∂_v) = H^d(X_v, ∂X_v), and B^d(G_v, ∂_v) is the image of c : H^d_b(X_v, ∂X_v) → H^d(X_v, ∂X_v).

**Three facts.**

- *(F1)* By excision the restrictions give an isomorphism H^d(X, Y) ≅ ⊕_v H^d(X_v, ∂X_v), also over ℚ.
- *(F2)* The maps H^d_b(X, Y) → H^d_b(X) and H^d_b(X_v, ∂X_v) → H^d_b(X_v) are isomorphisms. This follows from the long exact sequences: Y and ∂X_v have finitely many components, their fundamental groups are amenable, so their bounded cohomology is zero in the degrees d − 1 ≥ 1 and d.
- *(F3)* The restriction H^d_b(X) → ⊕_v H^d_b(X_v) is onto. This is Theorem 1 of M. Bucher, M. Burger, R. Frigerio, A. Iozzi, C. Pagliantini, M. B. Pozzetti, *Isometric embeddings in bounded cohomology*, [arXiv 1305.2612](https://arxiv.org/abs/1305.2612). (The bounded cohomology of a space is that of its fundamental group, by Gromov.)

For β in H^d_b(X) let β̂ in H^d(X, Y) be the image under c of the class in H^d_b(X, Y) that corresponds to β by (F2). In the same way every ω in H^d_b(X_v) has a relative class ω̂ in H^d(X_v, ∂X_v), and B^d(G_v, ∂_v) is the set of all these ω̂. By naturality the component of β̂ at v in (F1) is the relative class of β|_{X_v}.

**Part 1.** Let Φ be the composition of the inverse of (F1) with the map H^d(X, Y) → H^d(X). It is defined over ℚ. For β in H^d_b(X) the class c(β) is the image of β̂. So c(β) = Φ((ω̂_v)_v) with ω_v = β|_{X_v}, and B^d(Γ) ⊂ Φ(⊕_v B^d(G_v, ∂_v)). Conversely let ω_v in H^d_b(X_v) be given for all v. By (F3) there is β in H^d_b(X) with β|_{X_v} = ω_v for all v. Then Φ((ω̂_v)_v) = c(β) is in B^d(Γ). ∎

**Part 2.** The image of a rational subspace under a linear map that is defined over ℚ is rational, and so is a finite direct sum of rational subspaces. The second sentence is Löh's Theorem 1.7. ∎

**Part 3.** *First case.* The exact sequence H^{d−1}(X_v) → H^{d−1}(∂X_v) → H^d(X_v, ∂X_v) → H^d(X_v) shows that the last map, call it j, is injective. By (F2) it maps B^d(G_v, ∂_v) onto B^d(G_v). Let x in B^d(G_v) be rational. Then x is in the image of j, so it restricts to 0 in H^d(∂X_v; ℝ), hence also in H^d(∂X_v; ℚ), because H^d( · ; ℚ) → H^d( · ; ℝ) is injective. So x = j(y) with y rational, and y is in B^d(G_v, ∂_v), since j is injective. As the elements x span B^d(G_v), the elements y span B^d(G_v, ∂_v).

*Second case.* If H^d_b(G_v) = 0, then B^d(G_v, ∂_v) = 0 by (F2).

*Third case.* Let G_v be finitely generated and hyperbolic relative to the finite family 𝒫 = (P_j) of finitely generated amenable subgroups. We may assume that 𝒫 is not empty: otherwise add the trivial group. Let (Z, ∂Z) be a pair of CW-complexes for (G_v, 𝒫), made like (X_v, ∂X_v): Z is a classifying space of G_v, and ∂Z is the disjoint union of classifying spaces of the P_j.

(a) *c : H^d_b(Z, ∂Z) → H^d(Z, ∂Z) is onto.* For the cohomology of the pair of groups this is a theorem of I. Mineyev and A. Yaman for d ≥ 2; another proof is in F. Franceschini, *A characterization of relatively hyperbolic groups via bounded cohomology*, Groups Geom. Dyn. 12 (2018), 919–960, [arXiv 1505.04465](https://arxiv.org/abs/1505.04465), Theorem 1.1(a). The same paper, in the proof that the Gromov norm on H_k(X, Y) is a norm for relatively hyperbolic pairs, identifies the comparison map of the pair of groups with that of the pair of spaces.

(b) *H_d(Z, ∂Z; ℝ) has finite dimension.* Otherwise there are linearly independent classes h_1, h_2, … in it with ‖h_n‖_1 ≤ 1, and a linear functional f with f(h_n) = n for all n. By the universal coefficient theorem f is a class in H^d(Z, ∂Z), and by (a) it has a bounded relative cocycle z. Then n = |f(h_n)| ≤ ‖z‖_∞ for all n, a contradiction.

By (a) the image of c is all of H^d(Z, ∂Z). By (b) this is H^d(Z, ∂Z; ℚ) ⊗ ℝ, so it is rational.

(c) *Edge groups.* Every edge group at v is conjugate in G_v into some P_j. The conjugations give maps from the components of ∂X_v to ∂Z, and with the identity of G_v they give, up to homotopy, a map of pairs q : (X_v, ∂X_v) → (Z, ∂Z) that is a homotopy equivalence X_v → Z. (F2) holds for (Z, ∂Z) too. So by naturality the relative class in H^d(X_v, ∂X_v) of a class in H^d_b(X_v) = H^d_b(Z) is q* of its relative class in H^d(Z, ∂Z). Hence B^d(G_v, ∂_v) = q*(H^d(Z, ∂Z)). Since q* is defined over ℚ, this is rational. ∎

**Part 4.** Part 2 gives one direction. For the other let L_1, L_2 be the two copies of L in D, and let f : D → L_1 = L be the homomorphism that is the identity on both copies. For x in H^d(D) let π(x) = x − f*(x|_{L_1}). Then π(x) restricts to 0 on L_1. Since f* is a right inverse of the restriction to L_1, the sequence 0 → H^d(D, L_1) → H^d(D) → H^d(L_1) → 0 is exact and split over ℚ, and π is a projection onto H^d(D, L_1), defined over ℚ. By excision H^d(D, L_1) = H^d(L_2, T).

*We have π(B^d(D)) = B^d(L_2, T).* Let β be in H^d_b(D). Then β′ = β − f*(β|_{L_1}) is a bounded class with β′|_{L_1} = 0 in H^d_b(L_1), and c(β′) = π(c(β)). By Part 1 c(β′) = Φ(0, ω̂) with ω = β′|_{L_2}. This is the element ω̂ of H^d(L_2, T) = H^d(D, L_1). So π(B^d(D)) ⊂ B^d(L_2, T). Conversely let ω be in H^d_b(L_2). By (F3) there is β with β|_{L_1} = 0 and β|_{L_2} = ω, and then π(c(β)) = c(β) = Φ(0, ω̂) = ω̂.

So if B^d(D) is rational, then so is its image B^d(L, T). ∎

**Part 5.** *d = 2.* Let E be the central extension of SL_2(ℤ[1/2]) by ℤ with the Euler class, and A ≅ ℤ² the subgroup generated by the center ⟨z⟩ and a lift of the matrix g with rows (0, −1) and (1, 1/2). Then H²(E; ℝ) = 0, so B²(E) = 0 is rational. The bounded classes of E *_A E form a line of irrational slope in H²(E *_A E; ℝ) = ℝ²: see "A second group, with a shorter proof" in `simplicial-volumes-of-one-group-accumulate-at-zero`.

*d = 3.* Take the groups L and T ≅ ℤ² of `bounded-classes-of-degree-three-not-rational`. There L = B *_Λ B with H_2(B; ℚ) = H_3(B; ℚ) = 0, so H_3(L; ℚ) ≅ H_2(Λ; ℚ) by Mayer–Vietoris. This has dimension one: PSL_2(ℤ[1/2]) has index two in Λ, so H_2(Λ; ℚ) is a quotient of H_2(PSL_2(ℤ[1/2]); ℚ) ≅ H_2(SL_2(ℤ[1/2]); ℚ) ≅ ℚ (fact (Γ1) of `simplicial-volumes-of-one-group-accumulate-at-zero-proof`), and it is not zero, since the Euler class has a nonzero value on a 2-cycle of Λ (fact (Λ1) of `bounded-classes-of-degree-three-not-rational-proof`). So B³(L) is rational: it is 0 or everything. And B³(L *_T L) is not rational. ∎
