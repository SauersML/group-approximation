---
rg: 2
id: kervaire-conjecture-holds-for-all-groups-citation
kind: route
title: Import OpenAI's Kervaire theorem for groups
target: kervaire-conjecture-holds-for-all-groups
requires: []
---

**By citation.** OpenAI, [*The Kervaire theorem for groups*](https://github.com/openai/math/tree/main/preprints/The-Kervaire-Theorem-for-Groups-September-24-2026),
24 September 2026. Preprint, not refereed. OpenAI gives a Lean proof of Theorem 1.1 (`coefficient_injective`, note
`lean/docs/256.md` in the same repository); it was not run here.

- Theorem 1.1: for every group `A` and every `w` in `A * <t>` with exponent sum 1 or -1 in `t`, the map from `A` to
  `(A * <t>) / <<w>>` is injective.
- Corollary 1.2 (the Kervaire conjecture): if `A` is not trivial, then `(A * <t>) / <<w>>` is not trivial, for every `w`.
  For an exponent sum `d` other than 1 and -1 the quotient maps onto `Z/dZ`, which is not trivial (`Z/0Z = Z`).

**What we checked (2026-12-16).** The abstract, the two statements and the short proof of the corollary. The proof of
Theorem 1.1 was not read here.
