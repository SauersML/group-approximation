---
rg: 2
id: op-hadwiger-zero-one-dim-seven-proof
kind: route
title: If linear colourings fail for a facet with four elements, one outside vertex is so free that multiplication in the field with four elements chooses the order
target: op-hadwiger-zero-one-dim-seven
requires: [op-zero-one-bodies-scheme-lemma, op-hadwiger-zero-one-largest-facet, op-hadwiger-zero-one-codim-two, op-illumination-equals-covering]
---
We use the notation of [[op-zero-one-bodies-scheme-lemma]]: `V`, `Δ`, facets, good orders, schemes. By [[op-hadwiger-zero-one-largest-facet]] (cases 1 and 2) and [[op-hadwiger-zero-one-codim-two]] we may assume that `d = 7` and that the largest facets have exactly four elements. We give a scheme of length `2^7`; then part 1 of the lemma applies.

Let `N` be a facet with four elements and `R = V\N`, `|R| = 3`. For every facet `F`, `|N\F| = 4 - |F| + |F\N| >= |F\N|`. (1)

For `r in R` consider the condition

`P(N,r)`: *for all `i != j` in `N` the set `V\{r,i,j}` is in `Δ`.*

## Case 1: for some `N`, `P(N,r)` fails for all three `r in R`

We use parts 3 and 4 of the lemma with linear maps `g_Y`. For `|Y| = 1` all `φ_i = 1`. For `Y = R`, by (1), `|N\F| >= 3`; let the `φ_i` be the vectors `100, 010, 001, 111`, any three of which are a basis. For `Y = R\{r}` there are `i != j` in `N` with `V\{r,i,j} = Y ∪ (N\{i,j}) not in Δ`. Let `φ_i = φ_j` be one nonzero vector of `F_2^2`, and give the other two nonzero vectors to the other two elements of `N`. If `F\N = Y`, then by (1) `N\F` has at least two elements, and it is not `{i,j}`. So it contains two elements with different `φ`, and these span `F_2^2`. ∎

## Case 2: `P(N,r)` holds for some `N` and some `r in R`

Fix them and write `R = {1,2,3}` with `r = 1`. So

`V\{1,i,j} in Δ` for all `i != j` in `N`. (2)

In particular `{2,3} in Δ`. (3)

**A map `t`.** Identify `N` with the field `F_4` with four elements, and let `λ in F_4` be an element outside the subfield `F_2`. (The symbols `1,2,3` always mean the elements of `R`; the field is only used here and in (4).) Let `t : {0,1}^N -> N`, `t(z) = λ·Σ_{i in N, z_i = 1} i`.

(4) *Let `i != j` in `N`, and let `z, z' in {0,1}^N` differ exactly at `i` and `j`. Then `t(z) not in {i,j}` or `t(z') not in {i,j}`.* As `F_4` has characteristic 2, `t(z') = t(z) + λ(i+j)`. If `t(z) = i`, then `t(z') != i`, as `λ(i+j) != 0`, and `t(z') != j`, as `λ(i+j) != i+j`, because `λ` is not the unit of the field. The same holds with `i` and `j` exchanged.

**The orders.** For `s = (z,ρ)`, `z in {0,1}^N`, `ρ in {0,1}^R`, let `|z|` be the number of ones of `z`, and let `S = {y in R : ρ_y = |z| mod 2}`. The order `π^s` has the elements of `S` at the top, then the elements of `N` with `t(z)` as the highest one, then the elements of `R\S`; if `1 in R\S`, then `1` is the lowest of all. Otherwise the order is arbitrary. We say that `s` is *even* or *odd* according to `|z|`.

**Goodness.** Let `F` be a facet, `D = V\F`. If `j in D` and there is a set `D'` with `V\D' in Δ`, `j not in D'`, and all elements of `D'\D` above `j`, then `{l in F : l below j} ∪ {j} in Δ`, because this set does not meet `D'`. (5)

**The `2^7` pairs `(π^s,s)` form a scheme.** Let `F` be a facet, `D = V\F`, `T = D ∩ R`, and let the values of `s` on `F` be prescribed. We may choose `s` on `D`. By assumption `|D| >= 3`. In each case we first choose `z`, and then `ρ_y` for `y in T`, always such that `y not in S`. So `S ∩ T = ∅`. (6)

*`T = R`.* Then `F ⊆ N`, so `F = N`. By (6), `S = ∅ = F\N`, and `F` is good by part 2 of the lemma.

*`|T| = 2`,* `R\T = {y}`. Then `D ∩ N != ∅`, since otherwise `F` contains `N` properly. So we can choose `z` with `|z| mod 2 = ρ_y`. Then `S = {y} = F\N`, and `F` is good by part 2 of the lemma.

*`T = {1}`.* As `|D| >= 3`, `D` contains some `{1,i,j}`, `i != j` in `N`. By (2) `V\{1,i,j}` is a face containing `F`, so `D = {1,i,j}`. By (4) we can choose `z` with `t(z) not in {i,j}`. By (6), `1` is the lowest element, and for `j' = 1` the set in the definition of good is `{1}`. For `i` take `D' = {1,t(z),j}` in (5): `D'\D = {t(z)}` is above `i`. For `j` take `D' = {1,t(z),i}`. So `F` is good.

*`T = {2}` or `T = {3}`.* By symmetry let `T = {2}`. Then `1 in F`, `ρ_1` is prescribed, and `|D ∩ N| >= 2`. We choose `z` with `|z| mod 2 = ρ_1`, so that `1 in S`; if `D ∩ N = {i,j}`, we choose it in addition such that `t(z) not in {i,j}`. This is possible by (4), because then the two `z` with the right parity differ exactly at `i` and `j`. For `2`: it is in the lowest block and `1` is not. So the elements of `F` below `2` are in `{3}`, and the set in the definition of good is in `Δ` by (3). For `i in D ∩ N`: if `D ∩ N` has at least three elements, let `j',k'` be two of them different from `i`, and take `D' = {1,j',k'}` in (5); `D'\D = {1}` is above `i`. If `D ∩ N = {i,j}`, take `D' = {1,t(z),j}`; `D'\D = {1,t(z)}`, and both are above `i`. The same holds for `j`. So `F` is good.

*`T = ∅`.* Then `D ⊆ N`, `|D| >= 3`. Choose `z` with `|z| mod 2 = ρ_1`, so that `1 in S`. For `i in D` let `j',k'` be two other elements of `D`, and take `D' = {1,j',k'}` in (5); `D'\D = {1}` is above `i`. So `F` is good. ∎

The covering form follows from [[op-illumination-equals-covering]].

**A check by program.** `research/artifacts/op-convex/dim_seven_check.py` builds the orders of case 2, and those of part 5 of [[op-hadwiger-zero-one-all-dims]], for random complexes and tests the definition of a scheme. No failure was found. This is a test of the text, not part of the proof.
