---
rg: 2
id: hyperbolic-one-relator-virtually-special-via-openai
kind: route
title: "OpenAI: hyperbolic one-relator groups are virtually compact special"
target: hyperbolic-one-relator-groups-are-virtually-special
requires: []
---
**By citation.** OpenAI, [*Virtual compact specialness of hyperbolic one-relator groups*](https://github.com/openai/math/tree/main/preprints/Virtual-compact-specialness-of-hyperbolic-one-relator-groups-September-25-2026), 25 September 2026.

- Theorem 1.1 is part 1. It ends: "there are a finite-index subgroup H <= G, a finite connected nonpositively curved cube
  complex C, and a finite simplicial graph Lambda such that pi_1(C) = H and C -> S_Lambda is a cubical local isometry to the
  Salvetti complex of the right-angled Artin group defined by Lambda."
- Theorem 1.2 is part 2.
- Corollary 18.1 is part 3. It uses Kielak and Linton's theorems on virtually free-by-cyclic groups.

The proof uses the companion `one-relator-groups-without-bs-are-hyperbolic` at two points (their introduction).

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
