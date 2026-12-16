---
rg: 2
id: gersten-conjecture-fails-integrally-via-openai
kind: route
title: "OpenAI: two ramified regular local rings with a kernel in degree three and in degree five"
target: gersten-conjecture-in-k-theory-fails-integrally
requires: []
---
**By citation.** OpenAI, [*An integral degree-three Gersten counterexample*](https://github.com/openai/math/tree/main/preprints/An-Integral-Degree-Three-Gersten-Counterexample-September-26-2026), 26 September 2026, Theorem 1.1, for degree three, and
OpenAI, [*An integral counterexample to Gersten's conjecture*](https://github.com/openai/math/tree/main/preprints/An-Integral-Counterexample-to-Gerstens-Conjecture-September-25-2026), 25 September 2026, Theorem 1.1, for degree five.

- Degree three: "The ring A is a two-dimensional Noetherian regular local domain of mixed characteristic (0, 5) [...] In particular,
  K_3(A) -> K_3(Frac A) is not injective."
- Degree five: "Then A is a Noetherian regular local domain of dimension two and ker(K_5(A) -> K_5(Frac A)) is nonzero. Consequently
  the unrestricted integral Gersten conjecture has a negative answer."

Neither paper uses the other one.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
