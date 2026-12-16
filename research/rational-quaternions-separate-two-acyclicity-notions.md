---
rg: 2
id: rational-quaternions-separate-two-acyclicity-notions
kind: claim
title: "The rational quaternions of norm one have no bounded cohomology with real coefficients, but their second bounded cohomology is nonzero for some unitary representations"
distinct_from:
  rational-rotations-have-no-bounded-cohomology: "That is the vanishing for real coefficients. This is the non-vanishing for separable coefficients, and the printed question about the difference."
---

**The question.** Call a group *boundedly acyclic* if `H_b^n(Γ; R) = 0` for all `n > 0`, and *separably boundedly acyclic* if `H_b^n(Γ; E) = 0` for all `n > 0` and all separable dual Banach modules `E`. The second property implies the first. Is it really stronger?

- C. Campagnolo, F. Fournier-Facio, Y. Lodha and M. Moraschini, *Displacement techniques in bounded cohomology*, [arXiv:2401.08857](https://arxiv.org/abs/2401.08857) (2024), Problem 4.1, p. 24: "are there groups that are boundedly acyclic for trivial real coefficients, but that are not 𝔛^sep-boundedly acyclic? If yes, how can we detect the non-vanishing of the bounded cohomology for certain separable coefficients?"
- The same authors, *An algebraic criterion for the vanishing of bounded cohomology*, [arXiv:2311.16259](https://arxiv.org/abs/2311.16259), Remark 2.4, p. 14: "We do not know of an 𝔛^R-boundedly acyclic group that is not 𝔛^sep-boundedly acyclic."

The authors give an example in degree two alone: the lift of Thompson's group `T` to the line, extended by a group of order two. The question is about all degrees at once.

**The answer is yes, and it follows from two printed theorems.** Neither paper says so. The first version of this page did not know this.

- M. Bargagnati and E. Bogliolo, [arXiv:2412.15463](https://arxiv.org/abs/2412.15463) (December 2024), Theorem 1(1). Let `d >= 3`, let `F < F'` be permutation groups of `{1, ..., d}` such that `F'` preserves the orbits of `F`, and let `F'` be 2-transitive. Then Le Boudec's group `G(F, F')`, which acts on the tree `T` with `d` edges at every vertex, is boundedly acyclic for real coefficients. If `F` acts freely, this group is discrete. It is compactly generated in all cases, so here it is finitely generated. An example is `d = 4`, `F` the Klein four-group, `F' = A_4`.
- I. Chatterji, T. Fernós and A. Iozzi, [arXiv:1212.1585](https://arxiv.org/abs/1212.1585), Theorem 1.1 and the corollary on dimensions that follows it. Let a group act on a finite-dimensional CAT(0) cube complex `X`, for example a tree, without a finite orbit in `X` or in its visual boundary. Then its second bounded cohomology is nonzero with coefficients in `ℓ^p(𝔥(X)^n)`, for all `n >= 2` and `1 <= p < ∞`. Here `𝔥(X)` is the set of half-spaces. They write that Monod and Shalom, and Mineyev, Monod and Shalom, had proved non-vanishing of this kind before for a class of spaces that contains the trees.
- `G(F, F')` contains the free product of `d` copies of the group of order two, which acts on `T` as on its Cayley graph. So no orbit in `T` or in its boundary is finite, and the second theorem applies. For `p = 2` the coefficients are a separable Hilbert space with a unitary action.

So `G(F, F')` with `F` free and `F'` 2-transitive is a finitely generated group that is boundedly acyclic, but not separably boundedly acyclic. The rest of this page is a second example, of another kind: an arithmetic group.

**The second example.** Let `H` be the algebra of Hamilton's quaternions over the rational numbers, and let `Γ` be the group of its elements of norm one: the rational points of the 3-sphere, `a^2 + b^2 + c^2 + d^2 = 1`.

**Theorem.**

1. `H_b^n(Γ; R) = 0` for all `n > 0`.
2. For every odd prime `p` there is an irreducible continuous unitary representation `π` of `SL_2(Q_p)` on a separable Hilbert space with `H_b^2(Γ; π) ≠ 0`. Here `Γ` acts through its embedding in the norm one group of the quaternion algebra over `Q_p`, which is isomorphic to `SL_2(Q_p)`.

**How close the theorem is to print.** Very close. The theorems are Monod's, and we only put them together.

- For part 1: by Corollary 1.13 of [arXiv:0710.5361](https://arxiv.org/abs/0710.5361) (p. 5; Corollary 1.14 in the journal) the group `Γ` has the same bounded cohomology with real coefficients as the adelic group. Monod adds there: "we would need a vanishing for p-adic groups and trivial coefficients." Theorem A of [arXiv:2407.01709](https://arxiv.org/abs/2407.01709) gives this vanishing, for one `p` at a time. What remains is the step from every single `p` to all `p` together, with one bound. We did not find this step in print. It is `adelic-building-groups-have-no-bounded-cohomology`, and its method is also taken from the second paper.
- For part 2: Proposition C of the second paper gives the representation. The rest is the standard restriction to a lattice.

**How to detect it.** For groups that act on trees or on finite-dimensional cube complexes the second part of the question has a printed answer: the classes of Chatterji, Fernós and Iozzi, with values in `ℓ^p` of tuples of half-spaces. For the rational quaternions there is a partial answer. Every separable dual module is semi-separable, so a theorem of Monod applies (J. reine angew. Math. 640 (2010), Theorem 1.13; Theorem 1.12 in the arXiv version): if `H_b^n(Γ; W) ≠ 0` for some `n`, then `W` contains a nonzero closed submodule on which the action of `Γ` extends continuously to the adelic group. So an irreducible `W` can be seen only if it comes from the adelic group, and by part 2 some of these are seen. The condition is necessary, not sufficient: the trivial module `R` extends, and it is not seen in positive degrees.

**Remarks.**

- The other half of the printed problem asks whether binate groups are separably boundedly acyclic. This is not touched here.
- `Γ` is countable, but not finitely generated. The groups `G(F, F')` above are finitely generated examples.

**Search.** 16 December 2026: three web searches on this question, the list of all papers on the arXiv that contain the words "boundedly acyclic", the relevant sections of the two papers above, a search for the word "separable" in the texts of [arXiv:2411.03761](https://arxiv.org/abs/2411.03761), [arXiv:2407.07703](https://arxiv.org/abs/2407.07703), [arXiv:2603.24687](https://arxiv.org/abs/2603.24687) and [arXiv:2610.35222](https://arxiv.org/abs/2610.35222), and the index of this repository. We found no earlier answer then. This search missed the paper of Bargagnati and Bogliolo. Later on the same day nov-4 found that this paper and the one of Chatterji, Fernós and Iozzi together give the answer. MathSciNet and zbMATH were not searched.

**Status.** The printed question is answered by the two papers above; what this page adds is the second example, and in it the step to all primes at once. The theorem on the rational quaternions is proved in `rational-quaternions-separate-two-acyclicity-notions-pf`. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none in the proof; it corrected a sentence on this page that said too much, under "How to detect it". It did not have Monod's book in the original. No proof assistant was used, and no human expert has read it. The reader's impression is that part 2 alone may be known to experts, since Monod calls the statement on `SL_2(Q_p)` folklore. The new input is the step to all primes in part 1. The paragraph "How close the theorem is to print" and the page numbers were added after the review, and so was the part on the groups `G(F, F')`. nov-4 found that part, and the author of this page compared its hypotheses with the texts of the two papers; the proofs in these papers were not checked.
