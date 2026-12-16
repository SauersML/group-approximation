---
rg: 2
id: connes-bicentralizer-problem-has-a-positive-answer
kind: claim
title: "Every faithful normal state on a type III_1 factor has trivial bicentralizer (Houdayer and Marrakchi)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Cyril Houdayer and Amine Marrakchi, [*The classification of flows on II_1 factors and Connes' bicentralizer problem*](https://arxiv.org/abs/2609.11462), arXiv 2609.11462v2, 5 October 2026, Theorems A and C.

**Statement.** 1. Let `M` be a type III_1 factor with a faithful normal state `φ`. Then the bicentralizer `B(M, φ)` consists of the scalars.
2. Let `α` and `β` be flows (actions of `R`) on the hyperfinite II_1 factor with full Connes spectrum. They are cocycle conjugate if and only if `Λ(α) = Λ(β)`, where `Λ` is the invariant of the paper that records the inner part of the flow. In particular there is exactly one outer flow with full Connes spectrum up to cocycle conjugacy, and it has the Rokhlin property.

**The question it answers.** Part 1 is Connes' bicentralizer problem; Haagerup had solved it for amenable factors. Part 2 settles Takesaki's classification problem for flows on the hyperfinite II_1 factor.

**What it gives us.** By part 1, an earlier result of the same authors and a result of Ando and Goldbring, as the paper explains, `(M, φ)` is W*-selfless for every type III_1 factor `M` and every faithful normal state `φ`. With a theorem of Isono, part 1 also gives the conjecture of Haagerup and Størmer: every pointwise inner automorphism of a type III_1 factor with separable predual is an inner automorphism composed with a modular one. A relative version, for inclusions of von Neumann algebras with separable preduals, is a theorem of OpenAI (`relative-bicentralizer-conjecture-holds`); as noted there, the absolute case had been announced by Houdayer and Marrakchi before.

**A second proof.** Shuoxing Zhou, [*A Poisson boundary solution to Connes' bicentralizer conjecture and Kadison's problem on MASA*](https://arxiv.org/abs/2611.24787), arXiv 2611.24787v1, 18 November 2026, Theorem A and Corollaries B and C, proves part 1 for factors with separable predual in a different way, with Poisson boundaries of von Neumann algebras, and also the relative conjecture. The paper is a preprint, not refereed; its author describes the use of GPT-6 Astra in detail. We read the statements, not the proofs.
