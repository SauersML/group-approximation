---
rg: 2
id: uchida-open-homomorphism-conjecture-holds
kind: claim
title: Open homomorphisms between Galois groups of solvably closed extensions of number fields come from field embeddings (OpenAI)
---

**ESTABLISHED (literature import)** by `uchida-open-homomorphism-conjecture-holds-citation`. The result is OpenAI's, not ours.

An algebraic extension `E` of a number field is *solvably closed* if it has no nontrivial abelian algebraic extension. Examples are the
algebraic closure and the maximal prosolvable extension.

**Theorem.** Let `E_1/F_1` and `E_2/F_2` be solvably closed Galois extensions of number fields. Every continuous open homomorphism
`alpha: Gal(E_1/F_1) -> Gal(E_2/F_2)` is induced by a unique field embedding `j: E_2 -> E_1`, that is, `g j = j alpha(g)` for all `g`.
There is no condition on the kernel of `alpha`.

**What it gives us.**

A direct consequence, with its proof. *Every continuous open homomorphism between the absolute Galois groups of two number fields is
injective.* Here `E_1` and `E_2` are both algebraic closures of `Q`. So `j` is onto, because `E_1` is
algebraic over the algebraically closed field `j(E_2)`. Hence `alpha(g) = j^-1 g j`, which is 1 only for `g = 1`. In particular such a group has no continuous open homomorphism to itself with a nontrivial kernel.

**What it does not say.** Nothing about homomorphisms whose image is not open, and nothing about fields other than number fields.

Source: OpenAI, *Open Homomorphisms of Global Solvably Closed Galois Groups*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Open-Homomorphisms-of-Global-Solvably-Closed-Galois-Groups-October-5-2026
