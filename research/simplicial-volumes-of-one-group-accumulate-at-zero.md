---
rg: 2
id: simplicial-volumes-of-one-group-accumulate-at-zero
kind: claim
title: For every d ≥ 4 there is one finitely presented group whose closed d-manifolds have arbitrarily small positive simplicial volume
---
**The group.** Let Γ = SL_2(ℤ[1/2]), and let g in Γ be the matrix with rows (0, −1) and (1, 1/2). It has trace 1/2, so in SL_2(ℝ) it is conjugate to a rotation by an angle that is not a rational multiple of π. Let

G = ⟨ Γ, s | s g s⁻¹ = g² ⟩.

This is an HNN extension of Γ, and it is finitely presented.

**Definitions.** ‖M‖ is the simplicial volume of a closed oriented manifold M, and ‖h‖_1 is the ℓ¹-seminorm of a real homology class h. A class in H²(G; ℝ) is *integral* (*rational*) if it is in the image of H²(G; ℤ) (of H²(G; ℚ)), and *bounded* if it has a bounded cocycle.

**Statement.**

1. H²(G; ℝ) has dimension two. The bounded classes in it form a line, and the only rational class on this line is 0. So there is a bounded class in H²(G; ℝ) that is not in the ℝ-linear span of the integral bounded classes.
2. There are classes v, u in H_2(G; ℤ), an integer E ≥ 1, an irrational number θ and a constant c > 0 with ‖av + bu‖_1 = c · |aE + bθ| for all real numbers a, b. So on integral classes of degree two the ℓ¹-seminorm takes arbitrarily small positive values.
3. Let d ≥ 4, let M be a closed oriented connected hyperbolic manifold of dimension d − 2, and let P = G × π_1(M). For every ε > 0 there is a closed oriented connected d-manifold N with π_1(N) ≅ P and 0 < ‖N‖ < ε.

**Idea.** The relation s g s⁻¹ = g² leaves no freedom to a bounded class. Such a class comes with a homogeneous quasimorphism φ on a central extension of G. On the part over Γ, φ has to be a multiple x · rot of the translation number, because Γ has no other quasimorphisms. Conjugation by s does not change φ, but the relation says that it doubles the element, up to a central correction. So the correction is −x · rot of a lift of a power of g, and this is irrational for x = 1. The correction is the value of the class on a closed surface in G. On another surface, which lies in Γ, the class has the value xE with an integer E. The quotient of the two values is irrational, so no nonzero multiple of the class is rational.

**The printed questions.**

- R. Frigerio and A. Sisto, *Central extensions and bounded cohomology*, Annales Henri Lebesgue 6 (2023), 225–258, Question 1.16(1), page 231 (Question 16 in [arXiv 2003.01146](https://arxiv.org/abs/2003.01146)): "Does every bounded class in Hⁿ(G, ℝ) belong to the ℝ-linear subspace spanned by integral bounded classes?" By part 1 the answer is no, also for finitely presented groups. For finitely generated groups see `bounded-class-outside-the-span-of-integral-classes`. A picture and a short version for d = 4: `notes/four-manifolds-with-small-simplicial-volume.md`.
- C. Löh, *The spectrum of simplicial volume with fixed fundamental group*, Geometriae Dedicata 217 (2023), [arXiv 2205.14877](https://arxiv.org/abs/2205.14877), Question 1.2: "Let d ∈ ℕ and let Γ be a finitely presented group with dim_ℝ H_d(Γ; ℝ) < ∞. Does the set SV_Γ(d) have a gap at zero?" Here SV_Γ(d) is the set of simplicial volumes of closed oriented connected d-manifolds with fundamental group Γ. By part 3 the answer is no for every d ≥ 4. For d ≤ 3 it is yes, since the set of all simplicial volumes of d-manifolds has a gap (Theorem 1.4 there).
- The same paper, Section 1.3: "it remains an open problem whether for all groups Γ of type FH_d the space N_d(Γ; ℝ) is rational or not." Here N_d(Γ; ℝ) is the space of classes with ‖·‖_1 = 0 in H_d(Γ; ℝ), and type FH_d means finitely presented with dim_ℝ H_d(Γ; ℝ) < ∞. It is not always rational: for d = 2 take G (part 2), for d ≥ 4 take P (part 3 and Theorem 1.7 there).

**What it rests on.** Three theorems. *(Burger and Monod; Heuer and Löh.)* Γ has no nontrivial quasimorphisms, and H²_b(Γ; ℝ) is spanned by the bounded Euler class: N. Heuer and C. Löh, *Transcendental simplicial volumes*, [arXiv 1911.06386](https://arxiv.org/abs/1911.06386), Proposition 3.1. *(Bucher, Burger, Frigerio, Iozzi, Pagliantini, Pozzetti.)* Bounded classes of the vertex groups extend to a graph of groups with amenable edge groups: *Isometric embeddings in bounded cohomology*, [arXiv 1305.2612](https://arxiv.org/abs/1305.2612), Theorem 1. *(Löh.)* For d ≥ 4 a gap for SV_Γ(d) is the same as a gap for the seminorm on integral classes: Theorem 1.7 of the paper above. We also use two standard facts: the duality between the ℓ¹-seminorm and bounded cohomology, and that closed hyperbolic manifolds have positive simplicial volume.

**A remark on graphs of groups.** Löh's Lemma 4.2 says for d ≥ 4: if a group of type FH_d is the fundamental group of a finite graph of groups with amenable edge groups, and every vertex group has a gap in degree d, then the group has a gap in degree d. In degree two, with the gap for the seminorm of integral classes, the same statement is false. The group G is an HNN extension of Γ with edge group ℤ, Γ has the gap because H_2(Γ; ℝ) is a line, and G has none. The last step of the printed proof does not hold as written: the space of bounded classes need not be rational when its image in the cohomology of the vertex groups and the kernel of this restriction are rational, and G shows this in degree two. For d ≥ 4 we do not know whether the lemma holds, and we do not use it. Part 3 does not contradict it: in the splitting of P that comes from G the edge group ℤ × π_1(M) is not amenable.

**What stays open.** Part (2) of the question of Frigerio and Sisto, on weakly bounded classes, for finitely presented groups, and both parts for them in degree three. For part (2) our group decides nothing: we do not know which classes of H²(G; ℝ) are weakly bounded.

**Search for earlier answers (2026-12-16).** Four web searches; the titles of the arXiv papers with "simplicial volume" and "fundamental group" or "spectrum" in the abstract; the two papers that cite Löh's paper according to Semantic Scholar; the text of the papers named here and of Fournier-Facio and Lodha, [arXiv 2111.07931](https://arxiv.org/abs/2111.07931), who found irrational simplicial volumes by a related method. The referee made eight more web searches and looked through arXiv listings and the titles of the papers that cite the three closest sources. MathSciNet and zbMATH were not searched. We found no earlier answer, and neither did the referee.
