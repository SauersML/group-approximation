---
rg: 2
id: hellinger-conjecture-for-boolean-functions-via-openai
kind: route
title: "OpenAI: Hellinger contraction with arbitrary Boolean output bias"
target: hellinger-conjecture-for-boolean-functions
requires: []
---

**By citation.** OpenAI, [*Hellinger contraction with arbitrary Boolean output bias*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in words: for every `n ≥ 1`, every Boolean function `f : {−1, 1}^n → {−1, 1}` with mean `m` and every `ρ` in `[−1, 1]` one has `H(m) − E H(T_ρ f) ≤ 1 − H(ρ)`, where `H(t) = √(1 − t^2)`. "Thus the conjecture is resolved positively in its full, unbalanced form."

**Lean.** OpenAI's [scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/119.md) on this topic lists only the second paper named on the claim page. Its statement file `CourtadeKumar.lean` has the bound of Courtade and Kumar. A Lean proof of the inequality above is not named there. We did not run anything.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The same for Corollary 8.1. Of the second paper only the abstract was read.
