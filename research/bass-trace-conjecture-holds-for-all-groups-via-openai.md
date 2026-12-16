---
rg: 2
id: bass-trace-conjecture-holds-for-all-groups-via-openai
kind: route
title: "OpenAI: traces of projective modules over complex group rings vanish on classes of infinite order"
target: bass-trace-conjecture-holds-for-all-groups
requires: []
---
**By citation.** OpenAI, [*The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture*](https://github.com/openai/math/tree/main/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026), 24 September 2026.

- Theorem 1.1 is part 1: "Let G be any discrete group. For every x in K_0(CG) and every infinite-order element g in G,
  HS_G(x)([g]_G) = 0."
- Corollary 9.1 is part 2: "For every discrete group G, the Hattori-Stallings trace of every class in K_0(ZG) is supported on
  [1]_G." It combines Theorem 1.1 with a restriction of Linnell on the coefficients of finite order. That the weak form
  follows, by adding up the coefficients, is said in the proof of Corollary 9.2.
- Corollary 1.2(i) is part 3.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/207.md)): Theorem 1.1, the trace rank for torsion-free groups and the idempotent theorem; the page does not name the integral form. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here. Exception: the short proofs of Corollaries 1.2 and 9.1 were read.
