---
rg: 2
id: hyperbolic-group-without-geometric-cat0-action-via-openai
kind: route
title: "OpenAI: a random construction of a hyperbolic group that has no geometric CAT(0) action"
target: hyperbolic-group-without-geometric-cat0-action
requires: []
---
**By citation.** OpenAI, [*A hyperbolic group with no geometric CAT(0) action*](https://github.com/openai/math/tree/main/preprints/A-hyperbolic-group-with-no-geometric-CAT0-action-September-25-2026), 25 September 2026, Theorem 1.1.

> There exist a finite connected two-dimensional aspherical simplicial complex K and a constant C < infinity with the following
> properties. (i) Every combinatorial edge loop of length l in the universal cover of K bounds a disk diagram with at most C l
> triangular faces. (ii) The group pi_1 K admits no geometric action on a proper complete CAT(0) space.

"Geometric" means proper, cocompact and by isometries. The theorem adds that `pi_1 K` is word-hyperbolic and that no finite
simplicial complex homotopy equivalent to `K` has a locally CAT(0) geodesic length metric inducing its topology. This is the
target; `pi_1 K` is torsion-free because it has a finite-dimensional classifying space.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/257.md)): a finite aspherical complex with linear filling whose hyperbolic group has no geometric action on a nonempty proper complete CAT(0) space. That the complex has dimension two, and that its finite models have no locally CAT(0) metric, is not in the Lean statement. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
