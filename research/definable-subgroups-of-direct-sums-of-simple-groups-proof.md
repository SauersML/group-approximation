---
rg: 2
id: definable-subgroups-of-direct-sums-of-simple-groups-proof
kind: route
title: "Parameters live in finitely many coordinates, and the other coordinates can be permuted"
target: definable-subgroups-of-direct-sums-of-simple-groups
requires: []
---
This is the proof in <https://www.proofforum.org/abs/PF:2026.000031>, in our words.

Let `G` be the direct sum of the groups `S_i`, `i` in `N`, all isomorphic to `S`. For a finite set `F` of indices let `P_F` be the sum of the `S_i` with `i` in `F` and `T_F` the sum of the others. So `G = P_F × T_F`, and `P_F` is finite.

**Normal subgroups.** *Every normal subgroup `N` of a direct sum of copies of `S` is the sum of some of the summands.* Let `x` be in `N` with component `x_i ≠ 1`. The centre of `S_i` is trivial, so `[x_i, s] ≠ 1` for some `s` in `S_i`. Then `[x, s]` is a nontrivial element of `N ∩ S_i`, which is normal in the simple group `S_i`. So `S_i ≤ N`. Hence `N` contains every summand in which one of its elements has a nontrivial component, and it is the sum of these.

**Subgroups of finite index.** Let `U` have finite index in `G`. It contains a normal subgroup `N` of finite index. By the above `N` is a sum of summands, and only finitely many are missing. So `T_F ≤ U` for some finite `F`.

**Proof of 1.** Let `g_1, ..., g_d` be in `G`. In each coordinate they give a tuple in `S^d`, so at most `q^d` different tuples occur. Choose one coordinate for each. A word in the `g_j` that is trivial in the chosen coordinates is trivial in all. So the group they generate embeds in a product of at most `q^d` copies of `S`.

**Proof of 2.** Let `H` be defined by a formula with the parameters `a_1, ..., a_t`. Choose a finite `F` such that all `a_j` lie in `P_F`. An automorphism of `T_F`, extended by the identity on `P_F`, is an automorphism of `G` that fixes all `a_j`. So it maps `H` to itself, and `H ∩ T_F` is invariant under all automorphisms of `T_F`. In particular it is normal in `T_F`, so it is a sum of summands. The permutations of the indices outside `F` give automorphisms of `T_F` that move every summand to every other one. So `H ∩ T_F` is 1 or `T_F`. In the first case the projection to `P_F` is injective on `H`, and `H` is finite. In the second case `H` has finite index.

Conversely a finite subgroup `{h_1, ..., h_r}` is defined by "`x = h_1` or ... or `x = h_r`". Let `H` have finite index. Then `T_F ≤ H` for some finite `F`, and `H` is the union of finitely many cosets `y_j T_F`. Since `P_F` has trivial centre, `T_F` is the centralizer of `P_F`. So `H` is defined by: for some `j`, `y_j^-1 x` commutes with all elements of the finite group `P_F`.

**Proof of 3.** Let `U` have finite index. It contains some `T_F`. Since `S` is perfect, the derived subgroup of `T_F` is `T_F`. So the derived subgroup of `U` contains the infinite, not soluble group `T_F`. ∎
