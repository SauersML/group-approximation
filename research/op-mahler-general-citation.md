---
rg: 2
id: op-mahler-general-citation
kind: route
title: Theorem 1.1 of the OpenAI preprint on the Mahler conjecture for general convex bodies
target: op-mahler-general
requires: []
---
Source: OpenAI, *The Mahler Conjecture for General Convex Bodies*, 22 September 2026, https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026/paper.pdf

**Theorem 1.1** (quoted). "For every integer n ≥ 1 and every convex body K ⊂ R^n, P(K) ≥ (n+1)^{n+1}/(n!)^2. Equality holds if and only if K is a simplex." There `P(K) = |K||(K-s(K))°| = inf_{z in int K} |K||(K-z)°|`, with `s(K)` the Santaló point. This is the claim.

The formal statement is in https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges (`GeneralMahler.lean`).
