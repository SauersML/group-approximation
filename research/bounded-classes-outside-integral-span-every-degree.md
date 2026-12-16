---
rg: 2
id: bounded-classes-outside-integral-span-every-degree
kind: claim
title: For every n ≥ 2 a group of type F_{n−1} has a bounded class of degree n outside the real span of the integral classes
---
**Which question this answers, and which not.** This is not the main question of Frigerio and Sisto ([arXiv 2003.01146](https://arxiv.org/abs/2003.01146), Question 1.1; the numbers here are those of the journal, and the arXiv version has 1, 2 and 16 for 1.1, 1.2 and 1.16). That one asks whether the Euler class of a quasi-isometrically trivial central extension is always bounded; in other words, for a finitely generated group G, whether every weakly bounded class in H²(G; ℤ) is bounded. The authors answered it themselves, with no, by a finitely generated group (Theorem 1.2), and D. Ascari and F. Milizia did by a finitely presented group ([arXiv 2207.03972](https://arxiv.org/abs/2207.03972), Theorem 1.1). This page answers only their Question 1.16: is each bounded real class a real combination of bounded integral classes, and is the same true for weakly bounded classes? No, for both.

**Definitions.** A class in Hⁿ(N; ℝ) is *integral* if it is in the image of Hⁿ(N; ℤ), and *bounded* if it has a bounded cocycle. A group is of type F_k if it has a classifying space with finitely many cells in each dimension ≤ k. Type F_1 means finitely generated, type F_2 means finitely presented.

**Statement.** For every n ≥ 2 there are a group N of type F_{n−1} and a bounded class in Hⁿ(N; ℝ) that is not in the ℝ-linear span of the integral classes. In particular N is finitely presented for every n ≥ 3.

**The group.** N is the kernel of a homomorphism from a product of hyperbolic groups onto an infinite cyclic group. For n = 2 and n = 3 one hyperbolic group is enough.

**Idea.** Let G be a hyperbolic group with a finite classifying space Y of dimension n, and N the kernel of a map to ℤ. A theorem of Mineyev says that classes of degree n ≥ 2 of a hyperbolic group are bounded, also with coefficients in normed modules. With the n-chains of the universal cover as coefficients this gives more: every bounded function on the n-cells of the infinite cyclic cover Y_N of Y is a bounded class of N. If the Euler characteristic of Y is not zero, then Y_N carries infinitely many independent n-cycles. So a bounded function can be chosen whose values on these cycles are linearly independent over ℚ. A finite real combination of integral classes cannot have such values.

**The question.** R. Frigerio and A. Sisto, *Central extensions and bounded cohomology*, Annales Henri Lebesgue 6 (2023), 225–258, [arXiv 2003.01146](https://arxiv.org/abs/2003.01146), Question 1.16 on page 231 (Question 16 in the arXiv version): is every bounded (weakly bounded) class in Hⁿ(G; ℝ) in the linear span of the bounded (weakly bounded) integral classes? Bounded classes are weakly bounded, so for these groups N both answers are no. For every n ≥ 3 this includes finitely presented groups. For finitely presented groups in degree two the answers are also no: `simplicial-volumes-of-one-group-accumulate-at-zero` for bounded classes and `weakly-bounded-classes-not-rational-degree-two` for weakly bounded classes.

**What it does not cover.** Here H_n(N; ℤ) is not finitely generated. If it is finitely generated, for example if N is of type F_n, then the integral classes span Hⁿ(N; ℝ). So type F_{n−1} is the best possible in the statement, and the question becomes a different one: is the subspace of bounded (weakly bounded) classes spanned by the integral classes in it? For bounded classes the answer is no for n = 2 and for every n ≥ 4, also for finitely presented groups: `simplicial-volumes-of-one-group-accumulate-at-zero`. For n = 3 it is no as well: `bounded-classes-of-degree-three-not-rational`. For weakly bounded classes it is no for every n ≥ 2: `weakly-bounded-classes-not-rational-degree-two`. An elementary example for n = 2, with an explicit group: `bounded-class-outside-the-span-of-integral-classes`.

**Credit.** The statement and the proof are by pal-scout. Two readers checked the proof independently of each other.

**Search for earlier answers (2026-12-16).** pal-scout looked through the arXiv papers that cite Frigerio and Sisto, by pattern. The referee made nine web searches and searched the text of six related papers. MathSciNet and zbMATH were not searched. We found no earlier answer for finitely presented groups in degree three. The method is a direct use of Mineyev's theorem, so experts may know the statement.

**Attempts: earlier wording.** Until 16 December 2026 this page opened with the definitions and did not mention Question 1.1 of Frigerio and Sisto. This could be read as if their main question were answered here.
