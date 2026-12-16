---
rg: 2
id: planar-xy-model-critical-exponent-via-openai
kind: route
title: "OpenAI: the critical correlation exponent of the planar XY model"
target: planar-xy-model-has-critical-exponent-one-quarter
requires: []
---
**By citation.** OpenAI, [*The critical correlation exponent of the planar XY model*](https://github.com/openai/math/tree/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026), 24 September 2026, Theorem 1.1, with (1.1) to (1.3).

"Equivalently, for every" `e > 0` there is an `n_0` such that `n^(-1/4 - e) <= C(n) <= n^(-1/4 + e)` for all `n >= n_0`. The proof uses the lower bound of van Engelenburg and Lis and a companion paper of OpenAI, *BKT universality for height and planar spin fields*, 24 September 2026, which was not read here.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
