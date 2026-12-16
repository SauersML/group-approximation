---
rg: 2
id: domain-without-small-cohen-macaulay-module
kind: claim
title: Some complete normal local domain of dimension three has no nonzero finitely generated maximal Cohen-Macaulay module (OpenAI; also claimed by Chen)
---

**ESTABLISHED (literature import)** by `domain-without-small-cohen-macaulay-module-citation`. The result is OpenAI's, not ours.

A *small Cohen--Macaulay module* over a Noetherian local ring `R` is a nonzero finitely generated `R`-module whose depth is the dimension of `R`.

**Theorem.** There is a three-dimensional complete Noetherian normal local domain `R` that contains the field `C` of complex numbers and has residue field `C`, such that no nonzero finitely generated `R`-module has depth three.

*Where `R` comes from.* Let `X` be a smooth connected projective complex surface and `H` an ample globally generated divisor on it. Let `R(X, H)` be the completion, at the vertex, of the ring of all sections of the multiples `jH`
with `j >= 0`. By the second theorem of the paper, if `R(X, H)` has a small Cohen--Macaulay module, then `K_X^2 - 2 c_2(X) <= 6 H^2`. The paper takes the Hirzebruch--Kummer cover with exponent seven
that belongs to the six lines through four points of the plane. As it says, this construction with its divisor `H` is in Section 7.2 of an earlier preprint of Cristian Anghel,
[arXiv:2609.02718](https://arxiv.org/abs/2609.02718), 2 September 2026, and the covers go back to Hirzebruch (1983). Here `H^2 = 1715` and
`K_X^2 - 2 c_2(X) = 13377`, which is more than `6 H^2 = 10290`. By a corollary the local ring at the vertex before completion has no small Cohen--Macaulay module either.

**Overlap with other work, as the paper tells it.** Liang Chen, *A local cohomology obstruction to small Cohen--Macaulay modules*, [arXiv:2609.24142](https://arxiv.org/abs/2609.24142), 21 September 2026,
proposes a different obstruction and claims an example of the same kind, from the cover with exponent six where OpenAI takes exponent seven. Cristian Anghel, [arXiv:2609.15589](https://arxiv.org/abs/2609.15589),
14 September 2026, had shown that the same section rings, before completion, have no *graded* maximal Cohen--Macaulay module.

**What it gives us.**

- *`R` has no finite Cohen--Macaulay extension domain.* As the paper says, a domain that contains `R`, is finite as an `R`-module and is Cohen--Macaulay would be a small Cohen--Macaulay module.
- Finite generation is the point. By Hochster, `R` has a *big* Cohen--Macaulay module: a module, finitely generated or not, on which every system of parameters is a regular sequence and whose
  quotient by the maximal ideal is not zero. If it were finitely generated, it would have depth three, against the theorem.
- No page of ours uses it so far.

**What it does not say.** Complete local domains of dimension at most two do have small Cohen--Macaulay modules. The theorem says nothing about positive or mixed characteristic.

Source: OpenAI, *A Complete Local Domain without a Small Cohen–Macaulay Module*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-Complete-Local-Domain-Without-a-Small-Cohen-Macaulay-Module-September-23-2026
