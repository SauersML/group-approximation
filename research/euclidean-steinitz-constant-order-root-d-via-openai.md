---
rg: 2
id: euclidean-steinitz-constant-order-root-d-via-openai
kind: route
title: "OpenAI: the Euclidean Steinitz-Bergstroem theorem"
target: euclidean-steinitz-constant-has-order-root-d
requires: []
---
**By citation.** OpenAI, [*The Euclidean Steinitz–Bergström theorem*](https://github.com/openai/math/tree/main/preprints/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026), 24 September 2026, Theorem 1.1 for part 1 and Theorem 1.2 for part 2.

- Part 1: "The same signs control all prefixes, and C is independent of d, N and the sequence."
- Part 2: "The constant in Theorem 1.1 also suffices here."
- The lower bound is explained after Theorem 1.2, with `d + 1` vectors that point to the corners of a regular simplex.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/097.md)): both parts, not the lower bound. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
