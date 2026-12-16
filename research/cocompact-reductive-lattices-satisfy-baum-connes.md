---
rg: 2
id: cocompact-reductive-lattices-satisfy-baum-connes
kind: claim
title: "The Baum-Connes conjecture holds for cocompact lattices in reductive Lie groups, in every rank (Ma, Tiwari and Yu)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Qiaochu Ma, Shivam Tiwari and Guoliang Yu, [*Decay rate and the Baum–Connes conjecture for high rank cocompact lattices*](https://arxiv.org/abs/2612.24252), arXiv 2612.24252v1, 15 December 2026, Theorems 1.1, 1.3 and 1.4 and Corollary 1.5.

**Statement.** 1. Let `G` be a Lie group with finitely many connected components whose identity component is reductive, let `Γ` be a cocompact lattice in `G`, and let `Λ` be a discrete group that contains `Γ` with finite index. Then the reduced assembly map (trivial coefficients) is an isomorphism for `Λ`.
2. The same holds for every finitely generated group that acts properly and cocompactly by isometries on a proper CAT(0) space of finite asymptotic Assouad–Nagata dimension, and so for every lattice in `SL_n(Q_p)` and `GL_n(Q_p)`, `n ≥ 2`.
3. All these groups have *decay rate zero*: if `f` is supported in the ball of radius `R`, then convolution by `f` has norm at most `e^(o(R))` times the 2-norm of `f`, uniformly in `f`.

**The question it answers.** The Baum–Connes conjecture for these lattices, for instance for cocompact lattices in `SL_n(R)` for every `n`. For `SL_3(R)` and `SL_3(C)` rapid decay was known by work of Lafforgue. Part 3 is weaker than rapid decay, and the authors show that it is enough.

**What it gives us.** For general groups the conjecture is false (`baum-connes-counterexample-group-exists`), so this shows which geometric groups are safe. A counterexample cannot be a group that acts properly and cocompactly on a proper CAT(0) space of finite asymptotic Assouad–Nagata dimension.

**Two neighbours.** For finitely generated torsion-free groups in general even injectivity of the reduced assembly map fails, also rationally, by a theorem of OpenAI (`assembly-map-of-a-torsion-free-group-not-injective`). With `l^1(G; A)` in place of the reduced crossed product, an isomorphism is reported for every discrete group and all coefficients (`bost-conjecture-holds-for-discrete-groups`, not established here and not used here).
