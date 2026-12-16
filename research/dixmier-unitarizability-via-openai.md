---
rg: 2
id: dixmier-unitarizability-via-openai
kind: route
title: "OpenAI: a discrete group is amenable if and only if it is unitarizable"
target: unitarizable-discrete-groups-are-amenable
requires: []
---

**By citation.** OpenAI, [*Unitarizability implies amenability for discrete groups*](https://github.com/openai/math/tree/main/preprints/Unitarizability-Implies-Amenability-for-Countable-Groups-September-23-2026), 23 September 2026, Theorem 1.1. Both parts of the target are the two parts of that theorem, with the same definitions.

OpenAI's list of formal proofs (`lean/formalization.yaml` in the same repository) names the declaration `OAI.Dixmier.current_main_theorem`. Its statement, in `lean/ComparatorChallenges/DixmierAllDiscrete.lean`, is the same theorem.

**How far this was read.** The introduction, Section 5 (assembly, induction from a subgroup, the amenable direction), Section 6 (group C*-algebras) and the formal statement. The sections with the main construction were not read here, and the Lean proof was not built here.
