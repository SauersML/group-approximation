---
rg: 2
id: separable-quotient-problem-is-independent-via-openai
kind: route
title: "OpenAI: a measure on all subsets of the continuum gives separable quotients, the continuum hypothesis gives a space without"
target: separable-quotient-problem-is-independent
requires: []
---

**By citation.** OpenAI, [*Relative independence of the separable quotient problem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Relative-independence-of-the-separable-quotient-problem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**The theorem in the source.** Theorem 1.1: "For each `F ∈ {R, C}`, ZFC proves the following implications. (i) If `c` is real-valued measurable, then `SQ_F` holds. (ii) If the continuum hypothesis holds, then `SQ_F` fails. Consequently, if ZFC with a measurable cardinal is consistent, then `SQ_F` is independent of ZFC. Consistency of its failure requires only consistency of ZFC." Corollary 1.2: "If ZFC is consistent, then `SQ_F^{ℵ_1}` is independent of ZFC for each `F ∈ {R, C}`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of part 2 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/323.md), statement file `SeparableQuotientNegative.lean`). We did not run it. Part 1 and the independence are outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
