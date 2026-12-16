---
rg: 2
id: turing-degrees-are-rigid-via-openai
kind: route
title: "OpenAI: every automorphism of the Turing degrees is the identity"
target: turing-degrees-are-rigid
requires: []
---
**By citation.** OpenAI, [*Rigidity of the Turing degrees*](https://github.com/openai/math/tree/main/preprints/Rigidity-of-the-Turing-degrees-September-24-2026), 24 September 2026.

- Theorem 1.1: "Every order automorphism of the full Turing-degree structure is the identity."
- Corollary 5.1: "The Turing-degree ordering is biinterpretable without parameters with full second-order arithmetic, in the
  sense of [11, Definition 7.5.1]." Here [11] is the manuscript of Slaman and Woodin.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/241.md)): every automorphism fixes every degree; the corollaries are not included. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
