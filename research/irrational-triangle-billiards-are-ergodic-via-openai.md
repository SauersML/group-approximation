---
rg: 2
id: irrational-triangle-billiards-are-ergodic-via-openai
kind: route
title: "OpenAI: invariant functions on the double of the triangle have no angular modes"
target: irrational-triangle-billiards-are-ergodic
requires: []
---
**By citation.** OpenAI, [*Ergodicity of triangular billiards with an irrational angle*](https://github.com/openai/math/tree/main/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026), 25 September 2026.

- Theorem 1: "Let Q be the interior of a nondegenerate Euclidean triangle with angles alpha, beta, gamma. Suppose that at least
  one of alpha/pi, beta/pi, gamma/pi is irrational. The unit-speed billiard flow, with specular reflection at the open sides, is
  ergodic on Q x S^1" for the normalized measure.
- Corollary 7 has the statements about eigenfunctions, in the interior and at the boundary.

The remark on rational angles is classical: the reflections generate a finite group of directions.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/150.md)): the ergodicity theorem; its title speaks of weak mixing, its text of ergodicity. OpenAI's list of results also says "weakly mixing";
the paper proves ergodicity and says that it does not claim mixing. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
