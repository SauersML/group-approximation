---
rg: 2
id: no-conjugate-points-without-npc-via-openai
kind: route
title: "OpenAI: a two-piece graph manifold with a metric without conjugate points"
target: no-conjugate-points-without-nonpositive-curvature
requires: []
---
**By citation.** OpenAI, [*A Three-Manifold Without Conjugate Points and Without a Nonpositively Curved Metric*](https://github.com/openai/math/tree/main/preprints/A-Three-Manifold-Without-Conjugate-Points-and-Without-a-Nonpositively-Curved-Metric-September-24-2026), 24 September 2026.

- Theorem 1.1: "There exists a closed connected orientable smooth three-manifold M with a C^infinity Riemannian metric without
  conjugate points, such that M admits no C^infinity Riemannian metric whose sectional curvature is everywhere at most zero."
- The gluing is in the introduction; it is an instance of Leeb's Example 4.1.
- Theorem 2.1: `pi_1(M)` has no proper cocompact isometric action on a nonempty proper CAT(0) space.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/358.md)): the two statements about Riemannian metrics; the consequences for CAT(0) spaces and focal points are not in it. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
