---
rg: 2
id: doubling-hilbert-subset-without-embedding-via-openai
kind: route
title: "OpenAI: coloured strips at sparse scales give a doubling set in Hilbert space that no finite dimension can hold"
target: doubling-hilbert-subset-without-euclidean-embedding
requires: []
---
**By citation.** OpenAI, [*A doubling Hilbert subset with no finite-dimensional bi-Lipschitz embedding*](https://github.com/openai/math/tree/main/preprints/A-doubling-Hilbert-subset-with-no-finite-dimensional-bi-Lipschitz-embedding-September-25-2026), 25 September 2026.

- Theorem 1 is part 1: "There is a fixed subset S of real l_2, equipped with its induced Hilbert distance, whose doubling constant is
  at most 76800 and which admits no bi-Lipschitz embedding into R^k for any positive integer k, at any finite distortion."
- Corollary 6 is part 2.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/098.md)): both parts. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
