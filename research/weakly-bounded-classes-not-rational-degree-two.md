---
rg: 2
id: weakly-bounded-classes-not-rational-degree-two
kind: claim
title: A finitely presented group whose weakly bounded classes of degree two are not spanned by integral ones
---
**Definitions.** A class in Hⁿ(G; ℝ) is *integral* if it is in the image of Hⁿ(G; ℤ). It is *bounded* if it has a bounded cocycle, and *weakly bounded* if it has a cocycle ω for which ω(G, g_2, …, g_n) is a bounded set for all fixed g_2, …, g_n. For n = 2 and a finitely generated group G, an integral class is weakly bounded exactly when the central extension by ℤ that it describes is quasi-isometric to the product ℤ × G, by a map over G (Neumann and Reeves).

**Statement.** There is a finitely presented group D, all of whose homology groups H_i(D; ℤ) are finitely generated, with the following properties.

1. There is a bounded class α in H²(D; ℝ) that is not in the ℝ-linear span of the weakly bounded integral classes.
2. For every n ≥ 2 the group G = D × ℤⁿ⁻² has a weakly bounded class in Hⁿ(G; ℝ) that is not in the ℝ-linear span of the weakly bounded integral classes.

More precisely, H²(D; ℝ) contains a plane N, defined over ℚ, and a basis e_1, e_2 of N of rational classes, such that a class xe_1 + ye_2 in N is weakly bounded if and only if (x, y) is a multiple of (1, τ), where τ = (1 + √5)/2.

**The question it answers.** R. Frigerio and A. Sisto, *Central extensions and bounded cohomology*, Annales Henri Lebesgue 6 (2023), 225–258, [arXiv 2003.01146](https://arxiv.org/abs/2003.01146), Question 1.16 (Question 16 in the arXiv version), part (2): does every weakly bounded class in Hⁿ(G; ℝ) belong to the ℝ-linear span of the weakly bounded integral classes? We had the answer no for finitely generated groups (`bounded-class-outside-the-span-of-integral-classes`), and for finitely presented groups in degrees n ≥ 3 with large homology (`bounded-classes-outside-integral-span-every-degree`). This page gives the answer no for finitely presented groups in degree 2, and in every degree also when all homology groups are finitely generated.

Part (1) of the question, about bounded classes, has the answer no for finitely presented groups by `simplicial-volumes-of-one-group-accumulate-at-zero`. The groups there do not help with part (2), at least not in an evident way: a class may be weakly bounded without being bounded, so one has to exclude more. The group D here answers both parts in degree 2.

**What has to be found.** Let E be a finitely presented group with a subgroup A ≅ ℤ² on which every homomorphism E → ℝ is 0. Glue two copies of E along A. Every homomorphism p : A → ℝ gives a class δ(p) of degree two on the double, and

- if δ(p) is weakly bounded, then |p(a)| ≤ C|a|, where |a| is the word length in E;
- if p is the restriction of a homogeneous quasimorphism of E, then δ(p) is bounded.

This use of a double, for one cyclic edge group, is due to D. Ascari and F. Milizia, [arXiv 2207.03972](https://arxiv.org/abs/2207.03972), who found in this way a weakly bounded class that is not bounded.

So we want elements a of A that are very short in E, but only close to one line in A ⊗ ℝ = ℝ², and this line should have irrational slope.

**Idea.** Rotations of a circle do this. Take the piecewise linear homeomorphisms of the circle ℝ/3ℤ with breaks in ℤ[τ] and slopes powers of τ, and lift them to ℝ. Let A consist of the translations by c in ℤ[τ]. The translation number is a quasimorphism, and it is c on the translation by c. The Galois conjugate c′ of c gives the other direction in A. For c = 2λᵏ with λ = 1/τ the number c is tiny and c′ is of size 2τᵏ. We need that such tiny rotations are short, of length O(k).

They become short after one more step. On the *line* the small translation by λᵏ is short, because it is conjugate to the translation by 1 under the dilations by powers of λ. We glue the group of piecewise linear maps of the line to the group of the circle along the maps with support in a fixed interval. The commutator of a small translation of the line with a fixed map θ is again such a map with support in the interval, so it is an element of both groups. On the image of a piece where θ has slope μ, this commutator is a translation by (1 − μ)λᵏ. We take θ with slopes λ and τ² on two pieces whose images have length 1. With three rotated copies the shifts add up to the same number −2λᵏ⁺¹ everywhere on the circle, up to small corrections near three points. These corrections are scaled copies of three fixed maps, so they are short too.

**What is used from others.** That irrational rotations are distorted in finitely generated groups of piecewise linear homeomorphisms of the circle was proved by J. Banecki and T. Szarek, *Distortion in the group of circle homeomorphisms*, [arXiv 2104.11973](https://arxiv.org/abs/2104.11973); for smooth diffeomorphisms it is a theorem of A. Avila, [arXiv 0808.2334](https://arxiv.org/abs/0808.2334). The commutator of a small rotation with a fixed piecewise linear map is also the main tool of Banecki and Szarek, and they already have logarithmic lengths. New here is that the group is finitely presented, and that the translation number survives in it. The golden-ratio group and the fact that it has a finite presentation are due to S. Cleary; J. Burillo, B. Nucinkis and L. Reeves studied it and its circle version ([arXiv 1806.00108](https://arxiv.org/abs/1806.00108), [arXiv 2006.02401](https://arxiv.org/abs/2006.02401)). F. Fournier-Facio and Y. Lodha used the lift of the circle version to find a finitely presented group with algebraic irrational stable commutator length ([arXiv 2110.06286](https://arxiv.org/abs/2110.06286)); our proof that this lift is finitely presented is theirs.

**What this means for the question behind it.** Frigerio and Sisto wanted a yes to (2) in order to pass from integral to real coefficients: if every weakly bounded integral class is bounded and the span statement (2) holds, then every weakly bounded real class is bounded. Our example shows that (2) can fail for finitely presented groups, so this passage needs another argument. It does not show that the passage itself fails: the class α is bounded.

**Search for earlier answers (2026-12-16).** We looked for the words of the question in the papers that cite Frigerio and Sisto and that we could open, in particular the paper of Ascari and Milizia, F. Milizia, [arXiv 2107.09089](https://arxiv.org/abs/2107.09089), and [arXiv 2612.03386](https://arxiv.org/abs/2612.03386). We made three web searches and searched the titles of OpenAI's public mathematics and of our own graph. The referee made three more web searches. MathSciNet and zbMATH were not searched. This was a short search. We found no earlier answer, and neither did the referee.
