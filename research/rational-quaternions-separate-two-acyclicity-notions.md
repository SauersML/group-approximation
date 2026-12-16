---
rg: 2
id: rational-quaternions-separate-two-acyclicity-notions
kind: claim
title: "The rational quaternions of norm one have no bounded cohomology with real coefficients, but their second bounded cohomology is nonzero for some unitary representations"
distinct_from:
  rational-rotations-have-no-bounded-cohomology: "That is the vanishing for real coefficients. This is the non-vanishing for separable coefficients, and the printed question about the difference."
---

**The question.** Call a group *boundedly acyclic* if `H_b^n(Γ; R) = 0` for all `n > 0`, and *separably boundedly acyclic* if `H_b^n(Γ; E) = 0` for all `n > 0` and all separable dual Banach modules `E`. The second property implies the first. Is it really stronger?

- C. Campagnolo, F. Fournier-Facio, Y. Lodha and M. Moraschini, *Displacement techniques in bounded cohomology*, [arXiv:2401.08857](https://arxiv.org/abs/2401.08857) (2024), in the list of problems at the end: "are there groups that are boundedly acyclic for trivial real coefficients, but that are not 𝔛^sep-boundedly acyclic? If yes, how can we detect the non-vanishing of the bounded cohomology for certain separable coefficients?"
- The same authors, *An algebraic criterion for the vanishing of bounded cohomology*, [arXiv:2311.16259](https://arxiv.org/abs/2311.16259), remark "Strict inclusions": "We do not know of an 𝔛^R-boundedly acyclic group that is not 𝔛^sep-boundedly acyclic."

The authors give an example in degree two alone: the lift of Thompson's group `T` to the line, extended by a group of order two. The question is about all degrees at once.

**Answer: yes, there are such groups.** Let `H` be the algebra of Hamilton's quaternions over the rational numbers, and let `Γ` be the group of its elements of norm one: the rational points of the 3-sphere, `a^2 + b^2 + c^2 + d^2 = 1`.

**Theorem.**

1. `H_b^n(Γ; R) = 0` for all `n > 0`.
2. For every odd prime `p` there is an irreducible continuous unitary representation `π` of `SL_2(Q_p)` on a separable Hilbert space with `H_b^2(Γ; π) ≠ 0`. Here `Γ` acts through its embedding in the norm one group of the quaternion algebra over `Q_p`, which is isomorphic to `SL_2(Q_p)`.

**How to detect it.** The second part of the question has a partial answer for this group. Every separable dual module is semi-separable, so a theorem of Monod applies (J. reine angew. Math. 640 (2010), Theorem 1.13): if `H_b^n(Γ; W) ≠ 0` for some `n`, then `W` contains a nonzero closed submodule on which the action of `Γ` extends continuously to the adelic group. So an irreducible `W` can be seen only if it comes from the adelic group, and by part 2 some of these are seen. The condition is necessary, not sufficient: the trivial module `R` extends, and it is not seen in positive degrees.

**Remarks.**

- The other half of the printed problem asks whether binate groups are separably boundedly acyclic. This is not touched here.
- `Γ` is countable, but not finitely generated. We do not know a finitely generated example.

**Search.** 16 December 2026: three web searches on this question, the list of all papers on the arXiv that contain the words "boundedly acyclic", the relevant sections of the two papers above, a search for the word "separable" in the texts of [arXiv:2411.03761](https://arxiv.org/abs/2411.03761), [arXiv:2407.07703](https://arxiv.org/abs/2407.07703), [arXiv:2603.24687](https://arxiv.org/abs/2603.24687) and [arXiv:2610.35222](https://arxiv.org/abs/2610.35222), and the index of this repository. We found no earlier answer. MathSciNet and zbMATH were not searched.

**Status.** Proved in `rational-quaternions-separate-two-acyclicity-notions-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none in the proof; it corrected a sentence on this page that said too much, under "How to detect it". It did not have Monod's book in the original. No proof assistant was used, and no human expert has read it. The reader's impression is that part 2 alone may be known to experts, since Monod calls the statement on `SL_2(Q_p)` folklore. The new input is part 1.
