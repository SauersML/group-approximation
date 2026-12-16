---
rg: 2
id: self-similar-measures-entropy-formula-via-openai
kind: route
title: "OpenAI: the entropy-rate dimension formula with exact overlaps"
target: self-similar-measures-obey-the-entropy-formula
requires: []
---
**By citation.** OpenAI, [*The entropy-rate dimension formula for self-similar measures on the line*](https://github.com/openai/math/tree/main/preprints/The-entropy-rate-dimension-formula-for-self-similar-measures-on-the-line-September-24-2026), 24 September 2026, Theorem 1.1.

> For every finite nonempty indexed family phi_i(x) = r_i x + t_i on R with 0 < |r_i| < 1, and every strictly positive probability
> vector p, its self-similar measure satisfies dim_H mu = min{1, h_RW(Phi, p)/chi(Phi, p)}. No separation assumption is required;
> exact overlaps and repeated generators are allowed.

This is the target. The remark on random walks is only a translation: the entropy of the `n`-th step does not depend on whether the
maps are looked at as elements of a semigroup or of the group.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/148.md)): the formula, and two consequences without exact overlaps. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
