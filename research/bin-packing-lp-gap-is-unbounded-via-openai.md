---
rg: 2
id: bin-packing-lp-gap-is-unbounded-via-openai
kind: route
title: "OpenAI: additive hardness and unbounded configuration gaps in bin packing"
target: bin-packing-lp-gap-is-unbounded
requires: []
---
**By citation.** OpenAI, [*Additive hardness and unbounded configuration gaps in bin packing*](https://github.com/openai/math/tree/main/preprints/Additive-hardness-and-unbounded-configuration-gaps-in-bin-packing-September-24-2026), 24 September 2026, Theorem 1.2 for part 1, Theorem 1.3 and Corollary 1.4 for part 2.

- "Taking c = 1 contradicts Equation (1.3), so Theorem 1.2 disproves the Modified Integer Round-Up Conjecture."
- "Theorem 1.2 assumes no separation of complexity classes."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/118.md)): both parts, with `5B` items in part 1. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
