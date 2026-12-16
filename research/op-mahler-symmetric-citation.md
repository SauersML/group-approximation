---
rg: 2
id: op-mahler-symmetric-citation
kind: route
title: Theorem 1.1 of the OpenAI preprint on the symmetric Mahler conjecture
target: op-mahler-symmetric
requires: []
---
Source: OpenAI, *The symmetric Mahler conjecture and its equality cases*, 22 September 2026, https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf

**Theorem 1.1** (quoted). "For every integer n ≥ 1 and every origin-symmetric convex body K ⊂ R^n, |K||K°| ≥ 4^n/n!. Equality holds if and only if K is a linear Hanner body." The paper defines a linear Hanner body as an invertible linear image of a Hanner polytope, with the recursive definition used in the claim. This is the claim.

The formal statements are in https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges (`MahlerConjecture.lean`, `SymmetricMahlerEquality.lean`).
