---
rg: 2
id: op-hadwiger-dimension-three
kind: claim
title: Every convex body in R^3 is covered by 8 smaller positive homothets
---
**Statement.** Let `K ⊂ R^3` be a convex body. There are `λ in (0,1)` and `v_1,...,v_8 in R^3` with `K ⊆ ∪_{i=1}^8 (λK + v_i)`.

This is the bound of [[op-hadwiger-covering-conjecture]] for `d = 3`. Parallelepipeds need 8 (Observation 2.17 of the source); whether every other body needs at most 7 is left open there (Section 4).

**Status of the source (checked 2026-12-15).** A preprint of November 2026, not refereed. The authors say that an AI system found the proof; a Lean 4 formalization is among its arXiv files and was not run here. For centrally symmetric bodies (Lassak 1984) and bodies with a plane of symmetry (Dekster 2000) the bound was known before.
