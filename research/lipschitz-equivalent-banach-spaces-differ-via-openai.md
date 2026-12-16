---
rg: 2
id: lipschitz-equivalent-banach-spaces-differ-via-openai
kind: route
title: "OpenAI: separable Banach spaces with the same Lipschitz structure and different linear structure"
target: lipschitz-equivalent-separable-banach-spaces-differ
requires: []
---
**By citation.** OpenAI, [*Lipschitz Equivalent Separable Banach Spaces Need Not Be Linearly Isomorphic*](https://github.com/openai/math/tree/main/preprints/Lipschitz-Equivalent-Separable-Banach-Spaces-Need-Not-Be-Linearly-Isomorphic-September-24-2026), 24 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*Bi-Lipschitz Absorption of c0 Without a Linear Copy of c0*](https://github.com/openai/math/tree/main/preprints/Bi-Lipschitz-Absorption-of-c0-Without-a-Linear-Copy-of-c0-September-26-2026), 26 September 2026, Theorem 1.1, for part 2.

- Part 1: "The space X contains a linearly isometric copy of c_0(l_2), while Y contains no closed subspace linearly isomorphic to
  c_0(l_2). In particular, X and Y are not linearly isomorphic." The constants `4/21` and `76/25` are in the theorem.
- Part 2: "There is a separable real Banach space Z containing no closed linear subspace isomorphic to c_0, and an onto bi-Lipschitz
  map" from the direct sum of `Z` and `c_0`, with the maximum norm, to `Z`. The universality follows in the text after the theorem.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/324.md)): both parts, with the same constants in part 1. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
