---
rg: 2
id: central-cyclic-quotient-can-destroy-soficity
kind: claim
title: The quotient of a finitely generated residually finite Kazhdan group by a central infinite cyclic subgroup can be nonsofic
distinct_from:
  sofic-quotients-by-finite-normal-subgroups-are-sofic: "That is the positive result for finite normal subgroups; here the central subgroup is infinite cyclic and the conclusion is negative."
  sofic-quotients-by-kazhdan-normal-subgroups-are-sofic: "That is the open question for normal subgroups with property (T); an infinite cyclic subgroup does not have property (T), so this does not answer it."
  hyperlinear-nonsofic-group: "That asserts that some group is hyperlinear and nonsofic; this names the group and records what it says about central quotients."
---

Let `R = Z[1/2]`. Let `K_0(R)` be the group of `8 x 8` block upper triangular matrices over `R` with diagonal blocks of sizes
`1, 3, 3, 1`, where the two outer blocks are `1` and the two inner blocks lie in `SL_3(R)`. Let `z(t) = 1 + t E_18`. Then:

1. `K_0(R)` is finitely generated, residually finite and has property (T), and `z(R)` is central in it.
2. The group `K = K_0(R)/z(Z)` is not sofic.

Residually finite groups are sofic, so soficity is not preserved by quotients by a central infinite cyclic subgroup, even when the group is linear, finitely
generated, residually finite and Kazhdan. Hyperlinearity is preserved by all central quotients
(`central-quotients-preserve-hyperlinearity`), so `K` is hyperlinear.

`K` is the dyadic de Cornulier--Thom group. Part 2 is Theorem A of Burton and Juschenko, arXiv:2612.02968, an unrefereed
preprint of 2 December 2026.
