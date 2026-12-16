---
rg: 2
id: full-groups-with-minimal-orbit-closures-proof
kind: route
title: "Clopen invariant sets separate the minimal sets; near each minimal set the full group looks like an amenable LEF group; compactness and induction over isolated minimal sets do the rest"
target: full-groups-with-minimal-orbit-closures
requires:
  - spectrum-of-a-group
---

`Y` (not empty), `T` and `[[T]]` are as in the claim, and every orbit closure of `T` is minimal. So `Y` is the disjoint union of its minimal sets. Every `g` in `[[T]]` maps every invariant set to itself.

## 1. The space of minimal sets

**Lemma 1.** Let `Z` be a minimal set and `V` a clopen set with `Z ⊂ V`. Then there is a clopen invariant set `U` with `Z ⊂ U ⊂ V`.

*Proof.* Let `U` be the intersection of all `T^n V`, `n ∈ Z`. It is closed and invariant, and `Z ⊂ U ⊂ V`. We show that `Y \ U` is closed. Let `y_k ∉ U` converge to `y`, and suppose that `y ∈ U`. For each `k` choose `n_k` with `T^{n_k} y_k ∉ V` and `|n_k|` as small as possible. For every `N`, all `T^n y` with `|n| ≤ N` lie in the open set `V`, so `|n_k| > N` for large `k`. So `|n_k| -> ∞`. Pass to a subsequence such that all `n_k` have the same sign, say `n_k > 0` (otherwise replace `T` by its inverse), and such that `T^{n_k} y_k` converges to a point `z`. As `V` is open, `z ∉ V`. Let `j ≥ 1`. For large `k` we have `0 < n_k - j < n_k`, so `T^{n_k - j} y_k ∈ V`. As `V` is closed, `T^{-j} z ∈ V`. Let `L` be the set of limit points of the sequence `T^{-j} z`, `j -> ∞`. It is closed, invariant, not empty, and contained in `V` and in the orbit closure of `z`. This orbit closure is minimal, so it equals `L`, and `z ∈ L ⊂ V`. Contradiction. QED

Let `M` be the set of all minimal sets, with the topology whose basic open sets are the clopen invariant subsets `U` of `Y` (as sets of minimal sets). Two different minimal sets are disjoint, so by Lemma 1 they are separated by a clopen invariant set. So `M` is Hausdorff and totally disconnected. The map `Y -> M` is continuous, so `M` is compact, and its clopen subsets are exactly the clopen invariant subsets of `Y`: the preimage of a clopen set is clopen and invariant. `Y` has only countably many clopen subsets, so `M` is metrizable.

For clopen invariant `U` and `g ∈ [[T]]` let `e_U(g)` be equal to `g` on `U` and to the identity on `Y \ U`. This is an element of `[[T]]`, and `e_U` is a homomorphism. Let `N_Z` be the set of all `g ∈ [[T]]` that are the identity on a neighbourhood of `Z`. By Lemma 1 this neighbourhood can be taken clopen and invariant. `N_Z` is a normal subgroup. Put `S_Z = [[T]]/N_Z`.

**Lemma 2.** `S_Z` is amenable and LEF.

*Proof.* *`Z` infinite.* Then `T` has no periodic point in `Z`. Let `g = T^c` be the identity on `Z`. Then `c = 0` on `Z`, so `c = 0` near `Z`, and `g ∈ N_Z`. So `S_Z` is isomorphic to a subgroup of `[[T|Z]]`. `Z` is a Cantor set, because an infinite minimal set has no isolated point. So `[[T|Z]]` is amenable by Juschenko and Monod and LEF by Grigorchuk and Medynets, and both properties pass to subgroups.

*`Z` finite.* The elements of `[[T]]` that fix all points of `Z` form a subgroup `P` of finite index. Let `g ∈ P` and `z ∈ Z`. Near `z`, `g` equals `T^k`, where `k` is a multiple of the length of the orbit `Z`. Let `Q` be the set of all families `(k_z)`, `z ∈ Z`, of integers for which there is a `g ∈ P` with `g = T^{k_z}` near `z` for all `z ∈ Z`. It is a subgroup of `Z^p`, where `p` is the number of points of `Z`, so it is finitely generated and abelian. The class of `g` in `S_Z` depends only on `(k_z)`, so the image of `P` in `S_Z` is a quotient of `Q`. So `S_Z` has an abelian subgroup of finite index that is finitely generated. So it is amenable and residually finite, and residually finite groups are LEF. QED

## 2. Item 1

Let `F ⊂ [[T]]` be finite. If `g ≠ h` are in `F`, then there is a minimal set `Z` such that `g` and `h` have different images in `S_Z`; otherwise `gh^-1` would be the identity near every point. So finitely many `Z_1, ..., Z_m` are enough for all pairs, and the homomorphism from `[[T]]` to the product of the `S_{Z_i}` is injective on `F`. A finite product of LEF groups is LEF. So the piece of the multiplication table on `F` is found in a finite group.

## 3. Item 2

Let `H` be as in item 2. For clopen `U ⊂ M` let `H_U` be the group of all `h ∈ H` that are the identity on `U`. It is normal in `H`, since `H` maps `U` to itself. We have `H_∅ = H`, `H_M = 1` and `H_U ∩ H_V = H_{U ∪ V}`. Let `I` be the family of all clopen `U` with `H_U ≠ 1`. If `U, V ∈ I`, then `U ∪ V ∈ I` by the assumption on `H`. And `M ∉ I`. As `M` is compact, the sets of `I` do not cover `M`. Let `Z` be a point of `M` that lies in none of them. If `h ∈ H ∩ N_Z`, then `h` is the identity on a clopen `U` with `Z ∈ U`. So `U ∉ I`, `H_U = 1` and `h = 1`. So `H` is isomorphic to a subgroup of `S_Z`, and by Lemma 2 it is amenable.

Simple groups satisfy the assumption. A nonabelian free group satisfies it too: if two nontrivial normal subgroups had trivial intersection, they would commute, but the centralizer of a nontrivial element is cyclic, and a nontrivial normal subgroup is not cyclic. As it is not amenable, it is not a subgroup of `[[T]]`.

## 4. Item 3

Let `M` be countable. For clopen `U ⊂ M` let `G_U = e_U([[T]])`, the elements that are the identity outside `U`. Let `O` be the union of all clopen `U` for which `G_U` is amenable. If `G_U` and `G_V` are amenable, so is `G_{U ∪ V} = G_U x G_{V \ U}`. So by compactness `G_U` is amenable for every clopen `U ⊂ O`. If `O = M`, then `[[T]] = G_M` is amenable. Otherwise `M \ O` is a nonempty countable compact Hausdorff space, so it has an isolated point `Z` (Baire). Choose a clopen `W` with `W \ O = {Z}`. The kernel of `G_W -> S_Z` consists of the `g ∈ G_W` that are the identity on a clopen neighbourhood of `Z`. So it is the directed union of the groups `G_U` with `U` clopen and `U ⊂ W \ {Z} ⊂ O`, and it is amenable. `S_Z` is amenable by Lemma 2. So `G_W` is amenable and `Z ∈ O`, a contradiction.

## 5. Item 4

Now `(Y,T)` is a subshift and all orbits are infinite. The generators of `A(T)` in the claim are those of Nekrashevych: a cycle of three disjoint clopen sets by elements that are locally powers of `T` is a product of commuting cycles for which the powers are constant. `Y` has no isolated point: such a point would be isolated in its orbit closure, which is an infinite minimal set. So `Y` is a Cantor set, as he assumes throughout. The groupoid of a subshift is expansive (his Proposition 5.5), so `A(T)` is finitely generated by his Theorem 5.6.

*Sections.* If `U` is clopen and invariant and `g` is the generator that belongs to `V, i, j`, then `e_U(g)` is the generator that belongs to `V ∩ U, i, j`. So `e_U` maps `A(T)` to itself.

*The values at `Z`.* Restriction to `Z` maps `A(T)` to `A(T|Z)`. It is onto: let `V` be clopen in `Z` with `V, T^i V, T^j V` disjoint. Choose a clopen `V'` in `Y` with `V' ∩ Z = V`. For different `a, b` in `{0, i, j}` the clopen set `T^a V' ∩ T^b V'` does not meet `Z`. Remove from `V'` the six clopen sets `T^{-a}(T^a V' ∩ T^b V')`. The rest `V''` still has `V'' ∩ Z = V`, and `V'', T^i V'', T^j V''` are disjoint. The generator that belongs to `V'', i, j` restricts to the one that belongs to `V, i, j`. The kernel consists of the elements that are the identity on `Z`. As in Lemma 2 these are the elements of `A(T) ∩ N_Z`.

*The group.* `T|Z` is minimal and has no periodic points. So its groupoid is a minimal groupoid of germs, and `A(T|Z)` is simple by Nekrashevych, Theorem 1.1. It is not abelian: `Z` is a Cantor set and every orbit in it is infinite, so for a small clopen `V ≠ ∅` the five sets `V, T V, ..., T^4 V` are disjoint, and `A(T|Z)` contains a copy of `Alt(5)`. So `A(T|Z)` is prime. By the last two paragraphs `A(T)` is the group of all continuous sections of the sheaf with the values `A(T|Z)` over `M`: an element is determined by its values, elements that agree at `Z` agree near `Z`, and elements `g_1, ..., g_m` can be glued along a clopen partition `U_1, ..., U_m` of `M` to the product of the `e_{U_i}(g_i)`. As all values have trivial centre, `A(T)` has trivial centre. By item 4 of Theorem A in `spectrum-of-a-group` the spectrum of `A(T)` is `M`, and the prime at `Z` is `A(T|Z)`.
