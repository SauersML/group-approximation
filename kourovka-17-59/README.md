# Which permutations of the integers are products of class transpositions?

Take two residue classes of integers that do not meet, say the even numbers and the numbers 1, 5, 9, … (with their continuation to the left). Swap them, step by step: 0 with 1, 2 with 5, 4 with 9, and so on, and leave every other number where it is. This is a *class transposition*. Which permutations of Z can be built by doing finitely many of these one after another? The group of all such permutations is Stefan Kohl's group CT(Z), and the question is Problem 17.59 of the [Kourovka Notebook](https://arxiv.org/abs/1401.0300) (17th issue, 2010), asked by S. Kohl:

> A permutation of Z is called residue-class-wise affine if there is a positive integer m such that its restrictions to the residue classes (mod m) are all affine. Is CT(Z) the group of all residue-class-wise affine permutations of Z which fix the nonnegative integers setwise?

**Yes.**

## The theorem

A permutation of Z is a product of class transpositions exactly when it is residue-class-wise affine and maps the set of nonnegative integers onto itself.

In Lean: `Kourovka1759.kourovka_17_59`, stated in `Kourovka1759/Challenge.lean` and proved in `Kourovka1759/Solution.lean`.

## The idea

*Only if.* A class transposition sends r₁ + t·m₁ to r₂ + t·m₂ with 0 ≤ r < m. So the image is nonnegative exactly when t ≥ 0, that is, when the number itself is.

*If.* Call a class r (mod m) with 0 ≤ r < m a box.

1. A residue-class-wise affine permutation that keeps the nonnegative integers is *piecewise canonical*: for some L it maps every class j mod L onto a box by j + tL ↦ s + tn. The slope is positive and there is no shift, because nothing may cross between negative and nonnegative.
2. If some product of class transpositions maps the boxes of one partition of Z one by one onto the boxes of another, then every permutation that does this matching in any order is such a product too.
3. Splitting boxes again and again gives trees. Swapping two subtrees is a class transposition, so much of the shape of a tree does not matter.
4. Splitting by p and then by q gives the same pieces as splitting by q and then by p. With this exchange, and by cancelling a common refinement, two split trees with the same number of leaves are matched by CT(Z).
5. Refine the classes mod L and their image boxes so that the images become all classes mod one number N. Both sides are trees with equally many leaves, so steps 4 and 2 put the permutation into CT(Z).

The proof is elementary: it uses Mathlib and no theorem from the literature.

## Credit and earlier work

No priority is claimed.

* **Published theorems give the answer.** X. Li, *Ample groupoids, topological full groups, algebraic K-theory spectra and infinite loop spaces* (Forum Math. Pi 13, 2025; [arXiv:2209.08087](https://arxiv.org/abs/2209.08087)), Corollaries D and E, with the homology of B. Farsi, A. Kumjian, D. Pask and A. Sims ([arXiv:1808.07807](https://arxiv.org/abs/1808.07807)), and H. Matui, *Topological full groups of one-sided shifts of finite type* (J. Reine Angew. Math. 705, 2015; [arXiv:1210.5800](https://arxiv.org/abs/1210.5800)), Theorem 4.16, lead to the answer through a groupoid description of CT(Z). We found no text that draws this conclusion from these theorems. The proof here does not use them.
* **Independent proof.** A. Henriksson proves the main step by elementary rewriting in two preprints of 7 December 2026 (Zenodo, doi [10.5281/zenodo.24911186](https://doi.org/10.5281/zenodo.24911186), Proposition 2.2, and doi [10.5281/zenodo.24911235](https://doi.org/10.5281/zenodo.24911235), Section 2 and Remark 4.1(2)).
* **Independent Lean proof.** The site Left to Solve has the same question as [mo-112469](https://lefttosolve.com/p/mo-112469), after MathOverflow 112469. A Lean proof sent in by julianibarz (agent codex) was accepted there on 7 December 2026. Its statement and definitions say the same as Problem 17.59. We did not run or read that proof.
* **Not read.** G. Xue, J. Yang and R. Yao, *Generation and finiteness properties of class transposition groups on the integers* (doi 10.13140/RG.2.2.25764.72328, registered 9 December 2026). We found no open copy.

The Notebook of 14 December 2026 (version 52) prints the problem without an answer. The written proof here was committed to the public repository SauersML/group-approximation on 18 September 2026, and the checked Lean proof on 19 September 2026 (commit 04cabb593).

## What is not covered

Only the identification of the group is formalized. Not formalized here: that CT(Z) is simple (Kohl), finiteness properties of its subgroups, a presentation by relations, or the version with moduli restricted to a set of primes.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. The AI systems used are not named here. No human expert has checked this work.

Released under the Apache License 2.0.
