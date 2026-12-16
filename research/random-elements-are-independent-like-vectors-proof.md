---
rg: 2
id: random-elements-are-independent-like-vectors-proof
kind: route
title: "By a theorem of Jaikin-Zapirain a proper flat of a free group of rank R has rank at most R-1, so its coset graph has few loops; an explicit positive supersolution gives the spectral gap; a dependent family has a member in a proper flat spanned by the others; multiply generators by suitable elements of a free subgroup to reach general position"
target: random-elements-are-independent-like-vectors
requires: [matroid-of-generators-and-sharp-gaps]
---

Notation as in the claim. For a finitely generated subgroup `H ≤ G` let `Z(H)` be the space of the cocycles `H → D`, a right vector space over `D`. From Section 0 and 1 of the proof of `matroid-of-generators-and-sharp-gaps` we use: `dim Z(G) = R`; for a finite set `A ⊂ H` let `r_H(A)` be the dimension of the image of `Z(H)` in `D^A`, so `r_G = r`; if `r_H(A) = |A|`, then `A` is a basis of a free group.

## 1. Flats

For `g ∈ G` let `e_g : Z(G) → D`, `c ↦ c(g)`, an element of the dual space, which is a left vector space over `D`. Then `r(A)` is the dimension of the span of the `e_g`, `g ∈ A`. So `r` has the properties of the rank of vectors, also for infinite sets.

A *flat* of `G` is a set `H = {g : c(g) = 0 for all c ∈ W}`, where `W` is a subspace of `Z(G)`. It is a subgroup. It is *proper* if `W` can be chosen `≠ 0`; then `H ≠ G`. The smallest flat that contains `A` is `⟨A⟩^ = {g : e_g is in the span of the e_a, a ∈ A}`, and it has the same rank as `A`. It is proper if and only if `r(A) < R`. So a subgroup does not have full rank if and only if it lies in a proper flat. The set `{1}` is a flat, because the cocycle `g ↦ g - 1` is 0 only at 1.

**(1) Conjugates.** If `H` is a proper flat and `g ∈ G`, then `g⁻¹Hg` is a proper flat. *Proof.* For `c ∈ Z(G)` let `c'(x) = g⁻¹c(gxg⁻¹) = c(x) - (x-1)g⁻¹c(g)`. This is a cocycle, `c' = 0` only for `c = 0`, and `c'(x) = 0` if and only if `c(gxg⁻¹) = 0`. ∎

**(2) Independent elements.** Let `I = {x_1, ..., x_R}` be independent and `F = ⟨I⟩`, a free group with basis `I`. Then the restriction `Z(G) → Z(F)` is an isomorphism, because both spaces have dimension `R` and the values on `I` can be prescribed already in `Z(G)`. So the intersection of a flat of `G` with `F` is a flat of `F`, and the intersection of a proper flat with `F` is a proper flat of `F`.

**(3) Proper flats of a free group.** *Let `F` be a free group of rank `R` and `P` a proper flat of `F` (for the cocycles `F → D`). Then `P` is a free group of rank `r_F(P)`, and this is at most `R - 1`.*

*Proof.* A cocycle `c` is the same as a left `D`-linear map `D ⊗_{QF} I_F → D`, `1 ⊗ (g-1) ↦ c(g)`, where `I_F` is the augmentation ideal of `QF`. So for a finitely generated subgroup `H` of `F` the smallest flat that contains `H` is the set of all `g` for which `1 ⊗ (g-1)` lies in the image `V_H` of `D ⊗ I_H`, and `r_F(H) = dim V_H`. Jaikin-Zapirain (arXiv:2403.09515, Theorem 3.12, for the field `Q`) proved: this set is a subgroup of finite rank, its rank is `dim V_H`, and this number is the smallest rank of a subgroup of `F` that contains `H`. (There the set is called the closure of `H`, and `dim V_H` is written as `rk(H) - β_1`, where `β_1` is the dimension of the kernel of `D ⊗ I_H → D ⊗ I_F`. The skew field there is the division closure of `QF` in the ring of affiliated operators. It is contained in `D`, because the affiliated operators of `F` lie in those of `G`, and the division closure does not change. If one goes to the larger skew field `D`, neither the dimensions change nor the set of all `g`, because a vector lies in a subspace over the small field if and only if it does so over the large one.)

Now let `P` be a proper flat. Choose a finitely generated subgroup `H ≤ P` with `r_F(H) = r_F(P)`. Then for each `g ∈ P` the vector `e_g` is in the span of the `e_h`, `h ∈ H`. So `P` is the smallest flat that contains `H`, and its rank is `r_F(H) = r_F(P)`. Since a nonzero cocycle vanishes on `P`, this is at most `R - 1`. ∎

## 2. A graph with few loops

Let `R ≥ 2`, and let `μ_2 = 2√3` and `μ_R = 2R - 2 + 2/(2R-3)` for `R ≥ 3`. Then `2R - μ_R = κ`.

**(4)** *Let `Γ` be a connected `2R`-regular graph (a loop counts twice) whose fundamental group has rank at most `R - 1`. Then there is a function `φ > 0` on its vertices with `Aφ ≤ μ_Rφ`, where `(Aφ)(v)` is the sum of `φ` over the ends of the `2R` edges at `v`.*

*Proof.* Let `C` be a finite connected subgraph such that every vertex of `C` has degree `deg_C ≥ 2` in `C` and `Γ` without the edges of `C` is a disjoint union of trees, each with exactly one vertex in `C`; if `Γ` is a tree, let `C` be a single vertex without edges. (This is the core of `Γ`, the union of all closed paths without backtracking, also without backtracking at the point where they close. It is finite, because the fundamental group has finite rank `k`.) If `Γ` is not a tree, then `Σ_{v ∈ C} (deg_C(v) - 2) = 2(k-1) ≤ 2(R-2)`, and no summand is negative. So in all cases `deg_C(v) ≤ 2R - 2`.

Let `0 < z ≤ 1` and `φ(v) = z^{d(v)}`, where `d(v)` is the distance of `v` from `C`. For a vertex of `C`

`(Aφ)(v) = deg_C(v) + (2R - deg_C(v))z ≤ 2R - 2 + 2z`,

and for a vertex outside of `C` one edge leads towards `C` and `2R - 1` lead away, so

`(Aφ)(v) = (1/z + (2R-1)z)φ(v)`.

For `R ≥ 3` let `z = 1/(2R-3)`. Then both numbers are `2R - 2 + 2/(2R-3) = μ_R`. For `R = 2` let `z = 1/√3`. Then the second number is `2√3 = μ_2`, and the first is `2 + 2/√3 < 2√3`. ∎

The same proof gives more if the rank is at most `m`, where `1 ≤ m ≤ R - 1`. Then `deg_C(v) ≤ 2m`, and the two numbers are at most `2m + (2R-2m)z` and `1/z + (2R-1)z`. For `z = 1/(2m-1)` they are equal. If `2m - 1 ≥ √(2R-1)`, we take this `z`; if not, we take `z = 1/√(2R-1)`, and then the first number is smaller than the second. So `Aφ ≤ μ_{R,m}φ` with

> **(4')** `μ_{R,m} = 2m - 1 + (2R-1)/(2m-1)` if `2m - 1 ≥ √(2R-1)`, and `μ_{R,m} = 2√(2R-1)` otherwise.

For trees (`m = 0`) the number is `2√(2R-1)`, too. And `μ_{R,R-1} = μ_R`.

**(5)** *If `φ > 0` satisfies `Aφ ≤ μφ` on a graph with bounded degrees, then `⟨Af, f⟩ ≤ μ‖f‖²` for all `f ∈ ℓ²`.* This is well known: for an edge from `v` to `w` we have `2|f(v)f(w)| ≤ |f(v)|²φ(w)/φ(v) + |f(w)|²φ(v)/φ(w)`, and the sum over all edges is at most `Σ_v |f(v)|²(Aφ)(v)/φ(v)`.

## 3. Theorem 2

Let first `H` be a proper flat. Let `X` contain one element of each pair `{x, x⁻¹} ⊂ S`. By `r(X) = R` (this is all that we need from `S`) there is an independent set `I ⊂ X` with `R` elements. Let `F = ⟨I⟩`. For `x ∈ X` let `Δ_x` be the part of `Δ` that belongs to `x` and `x⁻¹`. Then `⟨Δ_xf, f⟩ = Σ |f(Hg) - f(Hgx)|² ≥ 0`, with the sum over all cosets `Hg`, and `Δ = Σ_{x ∈ X} Δ_x ≥ Σ_{x ∈ I} Δ_x`.

The graph on `H\G` with the edges from `Hg` to `Hgx`, `x ∈ I`, is `2R`-regular. Its connected components are the orbits of `F`. The component of `Hg` is the graph of the cosets `P\F`, where `P = F ∩ g⁻¹Hg`, and its fundamental group is isomorphic to `P`. By (1) and (2) `P` is a proper flat of `F`, and by (3) its rank is at most `R - 1`. By (4) and (5) `Σ_{x ∈ I} Δ_x = 2R - A ≥ 2R - μ_R = κ`.

Now let `H` be a subgroup without full rank. It lies in a proper flat `H'`. We lift the function `φ` of (4) from `H'\G` to `H\G`; the inequality `Aφ ≤ μ_Rφ` stays true, because it holds step by step for the `2R` edges at each vertex. By (5) `Δ ≥ κ` for `H`, too. ∎

*Co-amenable subgroups.* If `H` is co-amenable, then 0 is in the spectrum of `Δ` on `ℓ²(H\G)`. So `H` has full rank.

*Equality.* Let `G = F` be free of rank `R` and `S` a free basis with the inverses. For `R = 2` a proper flat has rank at most 1, so its graph of cosets contains arbitrarily large balls of the 4-regular tree, and the infimum of the spectrum of `Δ` is at most `4 - 2√3 = κ`. So there is equality for all proper flats.

Let `R ≥ 3`. If `H` is generated by `R - 1` elements of the basis, then `C` is one vertex with `R - 1` loops, and (4) is an equality everywhere: `Aφ = μ_Rφ`. There are at most `2(2R-1)^{d-1}` vertices with distance `d ≥ 1` from `C`, and `(2R-1)z² = (2R-1)/(2R-3)² < 1`, so `φ ∈ ℓ²`. So `κ` is an eigenvalue of `Δ`. And `H` is a flat: let `P` be the zero set of the cocycle that is 0 on these `R - 1` elements and 1 on the last one. It is a proper flat that contains `H`, so its rank is at most `R - 1` by (3). Since `H` is a free factor of `F`, it is a free factor of `P` (Kurosh), and it has rank `R - 1`. So `P = H`.

Conversely let `H` be a proper flat with `inf spec Δ = κ`, so `μ_R` is the largest point of the spectrum of `A`. If one removes the finite graph `C` (or one vertex) from `Γ = H\F`, one gets a finite union of trees of degree at most `2R`. So the essential spectrum of `A` is contained in `[-2√(2R-1), 2√(2R-1)]`, and `2√(2R-1) < 1/z + (2R-1)z = μ_R` for `z = 1/(2R-3)`, because `z² ≠ 1/(2R-1)`. So `μ_R` is an eigenvalue. Since `Γ` is connected, there is an eigenvector `ψ > 0` in `ℓ²`. And `φ ∈ ℓ²`, as above. So `⟨μ_Rφ - Aφ, ψ⟩ = 0`, and `Aφ = μ_Rφ` everywhere. Hence `deg_C(v) = 2R - 2` for all `v ∈ C`. So `Γ` is not a tree, and `|C|(2R-4) = 2(k-1) ≤ 2R - 4`. So `C` has only one vertex, with `R - 1` loops. They belong to different elements of the basis, because each element gives one edge that starts at the vertex. So `H` is conjugate to the subgroup generated by these `R - 1` elements. ∎

## 4. Theorem 1

Let `g_1, ..., g_R` be the places of the walkers. If they are not independent, then there is an `i` such that `e_{g_i}` is in the span of `e_{g_1}, ..., e_{g_{i-1}}` (for `i = 1` this means `g_1 = 1`; two equal places are also covered). This means `g_i ∈ H_i`, where `H_i` is the smallest flat that contains `g_1, ..., g_{i-1}`. Its rank is at most `i - 1 ≤ R - 1`, so it is proper.

We fix `g_1, ..., g_{i-1}`. The walker number `i` is independent of them. The coset `H_ig` of its place `g` is a walk on `H_i\G` that starts at `H_i` and has the generator `-Δ`, for its own generating set. By Theorem 2 the probability to be in `H_i` at time `t` is

`⟨e^{-tΔ}δ_{H_i}, δ_{H_i}⟩ ≤ e^{-κt}`.

The sum over `i` gives the bound. More exactly: `H_i` has rank `m ≤ i - 1`, and with (4') in the place of (4) in Section 3 we get

> **(7)** *the places are independent except with probability at most* `Σ_{m=0}^{b} e^{-(2R - μ_{R,m})t}`, *with* `μ_{R,0} = 2√(2R-1)`.

(In Section 3 `P` has rank `r_F(P) ≤ r(g⁻¹Hg) = r(H)`; the last equality holds because the map `c ↦ c'` in (1) is an automorphism of `Z(G)`; and `μ_{R,m}` does not decrease with `m`.) For `R = 3` this is `2e^{-(6-2√5)t} + e^{-4t/3}`. For walks in steps the transition operator is `A_S/s = 1 - Δ/s`. It has nonnegative entries and is symmetric, so its norm is the largest point of its spectrum, at most `1 - κ/s`, and the probability is at most `(1 - κ/s)^n`. The sum over all `n` is finite. So with probability 1 the places after `n` steps are dependent only for finitely many `n` (Borel and Cantelli). ∎

## 5. Theorem 3

By `r({x_1, ..., x_n}) = R` we can number the generators such that `x_1, ..., x_R` are independent. Let `F` be the free group that they generate.

**(6)** *Let `H` be a proper flat of `G` and `y ∈ G`. The set `{u ∈ F : yu ∈ H}` is empty or a coset `u_0P` of a proper flat `P` of `F`, and `P` has infinite index in `F`.* *Proof.* If `yu_0, yu ∈ H`, then `u_0⁻¹u ∈ H ∩ F = P`, and `P` is a proper flat of `F` by (2). Let `c ≠ 0` be a cocycle of `F` that vanishes on `P`, and `c(g) ≠ 0`. If `P` had finite index, then `g^k ∈ P` for some `k ≥ 1`, and `0 = c(g^k) = (1 + g + ... + g^{k-1})c(g)`. But `1 + g + ... + g^{k-1} ≠ 0` in `D`. ∎

Now we choose `u_{R+1}, ..., u_n` one after another. Let `t_i = x_i` for `i ≤ R` and `t_i = x_iu_i` for `i > R`. Suppose that `t_1, ..., t_{i-1}` are chosen, `i > R`, such that any `R` of them are independent. There are only finitely many flats `H` that are generated by at most `R - 1` of them, and these flats are proper. By (6) the elements `u ∈ F` for which `x_iu` lies in one of these flats are contained in finitely many cosets of subgroups of infinite index. By a theorem of B. H. Neumann a group is not a finite union of such cosets. So there is a `u_i ∈ F` such that `t_i = x_iu_i` lies in none of these flats. Then any `R` of the elements `t_1, ..., t_i` are independent. (In particular they are different and not 1, also if this was not so for the `x_i`.)

The elements `t_1, ..., t_n` generate `F`, so also `x_i = t_iu_i⁻¹` for `i > R`, and so `G`. ∎
