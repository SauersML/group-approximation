---
rg: 2
id: fifth-dimension-subgroup-and-exponent-three-citation
kind: route
title: "Import Vorobev's Lean proof that D_5 = γ_5 for these groups (not run by us)"
target: fifth-dimension-subgroup-and-exponent-three
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `GroupDimension.Palomar.D_five_eq_gamma_five_of_exp_three` and `GroupDimension.Palomar.D_five_eq_gamma_five_of_cubes_cyclic` in [`Challenge.lean`](https://github.com/ispacex/group-dimension/blob/533dc1c66d26de4863983fc303382151a593df3a/Challenge.lean), proved in [`Solution.lean`](https://github.com/ispacex/group-dimension/blob/533dc1c66d26de4863983fc303382151a593df3a/Solution.lean) and the folder of the development, at commit `533dc1c66d26de4863983fc303382151a593df3a`; registry entry [PALOMAR-2026-10-23-000007](https://palomar-registry.org/entry?id=PALOMAR-2026-10-23-000007&version=1). By the statement file the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statements to the claim.**

- `DSet n G` is the set of all `g` with `g - 1` in the `n`-th power of the kernel of the augmentation `Z[G] → Z`, so it is `D_n(G)`.
- `lowerCentralSeries k` starts with `G` at `k = 0`, so number 1 is `γ_2(G)` and number 4 is `γ_5(G)`.
- The second theorem assumes: `G/γ_2(G)` is finite; every `x` in `G` has some `x^(3^k)` in `γ_2(G)`; and there is `t` in `G` such that every `x^3` is a power of `t^3` modulo `γ_2(G)`. In the abelian 3-group `G/γ_2(G)` the cubes form a subgroup. If it is cyclic, its generator is a cube `t^3`, so the last condition holds. The conclusion is `D_5(G) = γ_5(G)`.
- The first theorem is the case that every `x^3` lies in `γ_2(G)`.
- The groups are those of `Type`, Lean's lowest universe, as is usual in such statements.
