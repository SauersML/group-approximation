---
rg: 2
id: mixing-implies-mixing-of-all-orders-via-openai
kind: route
title: "OpenAI: a failure of higher mixing gives a factor of zero entropy with finite labels, and one time direction cancels them"
target: mixing-implies-mixing-of-all-orders
requires: []
---

**By citation.** OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 8.1.

**The theorem in the source.** Theorem 1.1: "Every invertible mixing probability-preserving transformation is mixing of every finite order." The paper adds: "No standardness or countable-generation assumption is imposed on the original probability space." Corollary 8.1 gives endomorphisms and flows.

**Lean.** OpenAI's list of formal proofs names a Lean proof of Theorem 1.1 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/145.md), statement file `Rokhlin.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
