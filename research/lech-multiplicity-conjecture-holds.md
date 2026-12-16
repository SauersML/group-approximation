---
rg: 2
id: lech-multiplicity-conjecture-holds
kind: claim
title: Under a flat local homomorphism of nonzero Noetherian local rings the Hilbert-Samuel multiplicity does not decrease (OpenAI)
---

**ESTABLISHED (literature import)** by `lech-multiplicity-conjecture-holds-citation`. The result is OpenAI's, not ours.

For a nonzero Noetherian local ring `A` of dimension `d` with maximal ideal `a` the *Hilbert--Samuel multiplicity* `e(A)` is the limit of `d! length(A/a^N) / N^d` for `N` to infinity.

**Theorem.** If `R -> S` is a flat local homomorphism of nonzero Noetherian local rings, then `e(R) <= e(S)`.

There is no restriction on the dimensions, the residue fields or the characteristics.

**What it gives us.**

- *A limit of one method.* Some earlier approaches use finitely generated maximal Cohen--Macaulay modules over the source ring. The introduction points out that this cannot work for every ring, because of the ring in
  `domain-without-small-cohen-macaulay-module`; it adds that this ring does not rule out the weakly lim Ulrich sequences of Ma. The proof uses complexes instead.
- A corollary in the paper: over a complete Noetherian local domain `R` of positive characteristic the Dutta multiplicity of every short complex is at least `e(R)`; a short complex is a finite free complex in degrees 0 to
  `dim R` with homology of finite length and nonzero homology in degree 0. This is a case of a conjecture of Iyengar, Ma and Walker.
- No page of ours uses it so far.

**What it does not say.** The theorem gives no condition for equality.

Source: OpenAI, *Lech's multiplicity conjecture*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Lechs-multiplicity-conjecture-September-23-2026
