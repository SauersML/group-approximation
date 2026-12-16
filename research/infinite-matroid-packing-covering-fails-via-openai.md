---
rg: 2
id: infinite-matroid-packing-covering-fails-via-openai
kind: route
title: "OpenAI: two self-dual sums of uniform matroids without packing, covering or intersection"
target: infinite-matroid-packing-covering-fails
requires: []
---
**By citation.** OpenAI, [*A Counterexample to the Infinite Matroid Packing/Covering Conjecture*](https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Infinite-Matroid-Packing-Covering-Conjecture-September-24-2026), 24 September 2026.

- Theorem 1.1 is parts 1 and 2: "In ZFC, there exist a countably infinite set E and two infinite matroids M_0, M_1 on E such that
  M_i^* = M_i on the same labelled ground set for i = 0, 1, and" the union of independent sets is never `E`. "The pair (M_0, M_1) has no
  packing/covering partition."
- Corollary 1.2 is part 3 and says that the matroids are partitional.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/185.md)): all three parts, and counterexamples to the separate covering and packing conjectures. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
