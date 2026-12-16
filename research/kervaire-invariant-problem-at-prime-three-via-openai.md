---
rg: 2
id: kervaire-invariant-problem-at-prime-three-via-openai
kind: route
title: "OpenAI: survival of the mod-3 Kervaire classes"
target: kervaire-invariant-problem-at-the-prime-three
requires: []
---
**By citation.** OpenAI, [*The Kervaire invariant problem at the prime three*](https://github.com/openai/math/tree/main/preprints/The-Kervaire-Invariant-Problem-at-the-Prime-Three-September-24-2026), 24 September 2026.

- Theorem 1.1: "At the prime three, K = K_3 = {0, 2, 3}. Thus the surviving classes occur in stems 10, 106, and 322, and each admits
  an additive-order-three representative. The class b_1 and every b_j with j >= 4 fail to survive."
  Here `K` is the set of all `j` for which `b_j` survives, and `K_3` the set of those for which some element found by `b_j` has order three.
- Corollary 1.2 has the consequence for loop spaces, and one more on multiplications.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
