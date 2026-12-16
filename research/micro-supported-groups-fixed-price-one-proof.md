---
rg: 2
id: micro-supported-groups-fixed-price-one-proof
kind: route
title: A rigid stabilizer and the one of its exterior commute and together absorb every element that fixes an open set
target: micro-supported-groups-have-fixed-price-one
requires:
  - gaboriau-commensurated-chain-fixed-price-criterion
---

Notation as in the target. Two facts are used throughout.
- If `U ∩ V = ∅`, then `G_U` and `G_V` commute elementwise.
- If `g` is the identity on an open set `O`, then `g` commutes with every element of `G_O`. Indeed `g` preserves
  `O` and `X \ O`, and elements of `G_O` preserve both sets, act trivially on `X \ O`, and `g` acts trivially on `O`.

Faithfulness is used to pass from equality of homeomorphisms to equality in `G`.

**Step 0: `G_U` contains an infinite abelian group for every nonempty open `U`.**
- `X` has no isolated point. If `{x}` were open, an element of `G_{x}` would fix `X \ {x}` pointwise, hence also `x`,
  and would be trivial.
- So every nonempty open set contains two distinct points, hence two disjoint nonempty open subsets. Repeating this
  inside the second one gives pairwise disjoint nonempty open sets `U_1, U_2, ... ⊆ U`.
- Pick `1 ≠ g_i ∈ G_(U_i)`. The `g_i` commute, and they are pairwise distinct since `G_(U_i) ∩ G_(U_j) = 1` for
  `i ≠ j`. So `A = <g_1, g_2, ...> ≤ G_U` is infinite and abelian.

**Step 1: the pair.** `X` has two disjoint nonempty open sets `U, U'`. Put `V = X \ closure(U)`. Then `V ⊇ U'` is
nonempty, `U ∩ V = ∅`, and `U ∪ V` is dense, because its complement `closure(U) \ U` is the boundary of an open set
and has empty interior.

**Step 2: the chain.** Let `S` be the set of `g ∈ G` that are the identity on some nonempty open set. Define
- `Γ_1 = A`, an infinite abelian subgroup of `G_U` (Step 0);
- `Γ_2 = <Γ_1, G_V>`;
- `Γ_3 = <Γ_2, G_U>`;
- `Γ_4 = <Γ_3, S>`;
- `Γ_n = G` for `n ≥ 5`.

At each stage every added element `γ` satisfies `|γ^(-1) Γ_n γ ∩ Γ_n| = ∞`:
- `γ ∈ G_V` centralizes `A = Γ_1`, because `U ∩ V = ∅`.
- `γ ∈ G_U` centralizes `G_V ≤ Γ_2`, which is infinite by Step 0.
- Let `γ ∈ S` be the identity on the nonempty open set `W`. By density `W` meets `U` or `V`. Let `O` be the nonempty
  open set `W ∩ U` or `W ∩ V`. Then `G_O ≤ G_U` or `G_O ≤ G_V`, so `G_O ≤ Γ_3`. It is infinite by Step 0, and `γ`
  centralizes it because `γ` is the identity on `O`.
- `Γ_4 = <S>`, since `G_U` and `G_V` lie in `S`. If `g` is the identity on `W`, then `hgh^(-1)` is the identity on
  `hW`. So `S` is invariant under conjugation and `Γ_4` is normal in `G`. Hence `γ^(-1) Γ_4 γ ∩ Γ_4 = Γ_4` is infinite
  for every `γ ∈ G`.

`Γ_1` is infinite and amenable, all `Γ_n` are infinite, and the union is `G`. So `G` has fixed price one by
`gaboriau-commensurated-chain-fixed-price-criterion`. ∎
