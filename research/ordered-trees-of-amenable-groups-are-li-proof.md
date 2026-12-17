---
rg: 2
id: ordered-trees-of-amenable-groups-are-li-proof
kind: route
title: One order that is recurrent for a common amenable subgroup gives every vertex group the same height function
target: ordered-trees-of-amenable-groups-are-locally-indicable
requires: []
---

Orders are total and invariant from the left. An order on `A` has *Conrad's property* if for all `f, g > 1` in `A` there is an `n >= 1` with `f g^n > g`.

## Step 1. Conrad's property can be tested on powers

**Lemma 1.** Let `<` be an order on `A`, and let `C` be a subgroup such that every element of `A` has a positive power in `C`. If `<` has Conrad's property on `C`, then also on `A`.

*Proof.* Otherwise there are `f, g > 1` in `A` with `f g^n <= g` for all `n >= 1`. Equality cannot hold, since then `f g^(n+1) = g^2 > g`. So `f g^n < g` for all `n >= 1`. Multiplying `f g < g` from the left by powers of `f` gives `f^j g <= g` for all `j >= 0`. Choose `k >= 1` with `F = f^k` and `G = g^(2k)` in `C`. Then `F, G > 1`, and for all `n >= 1`

    F G^n  =  f^(k-1) · f g^(2kn)  <  f^(k-1) g  <=  g  <  g^(2k)  =  G.

This contradicts Conrad's property on `C`.

## Step 2. An amenable subgroup makes an order recurrent

**Lemma 2** (after Witte Morris). Let `H` be a countable left-orderable group and `C` an amenable subgroup. Then `H` has an order that has Conrad's property on `C`.

*Proof.* The set of all orders on `H` is a compact metrizable space, closed in `{0,1}^(H x H)`. The group `C` acts on it: `x <^c y` if and only if `x c^-1 < y c^-1`. As `C` is amenable, there is an invariant probability measure. By Poincaré's recurrence theorem, applied to each of the countably many `g` in `C`, almost every order `<` has the following property: if `x < y` and `g` is in `C`, then `x g^n < y g^n` for infinitely many `n >= 1`. Take such an order. Let `f, g > 1` in `C`. As `1 < f`, there is an `n >= 1` with `g^n < f g^n`. So `g <= g^n < f g^n`.

## Step 3. The height function

Let `<` be an order with Conrad's property on `A`, and let `c > 1` in `A`. By P. Conrad (1959) the smallest convex subgroup `D` that contains `c` has a largest convex subgroup `D'` that does not contain `c`, `D'` is normal in `D`, and `D/D'` is isomorphic, with its order, to a subgroup of the real numbers. Let `τ: D -> R` be this homomorphism, with `τ(c) = 1`. If `τ(x) < τ(y)`, then `x < y`. Hence

- `D` consists of the `x` in `A` with `c^-n < x < c^n` for some `n`;
- `τ(x)` is the number such that `c^p < x^q` for all integers `p`, `q > 0` with `p/q < τ(x)`, and `x^q < c^p` for all with `p/q > τ(x)`.

So `D` and `τ` are given by the order and by `c` alone. Write `D_A` and `τ_A` for them. **If two subgroups `A` and `B` of an ordered group contain `c` and both have Conrad's property, then `D_A ∩ B = D_B ∩ A`, and `τ_A = τ_B` on this group.**

## Step 4. The theorem

Let `G` be left-orderable and act on the tree as in the statement. If there are inversions, take the barycentric subdivision; the stabilizer of the middle of an edge contains the stabilizer of the edge with index at most 2, so the hypotheses still hold. Let `H` be a finitely generated subgroup of `G`, not 1. `H` acts on the tree with the same hypotheses. The orbit under `H` of a finite subtree that contains a vertex and its images under the generators is an invariant subtree `T` with a finite quotient. If the graph `H\T` is not a tree, then `H` maps onto its fundamental group, which is free and not 1, so `H` maps onto `Z`.

Let `H\T` be a tree. It lifts to a finite subtree of `T` with vertices `v_1, ..., v_m`, and `H` is the amalgam of the groups `H_i`, the stabilizers of `v_i`, along the stabilizers of the edges. Let `C` be the intersection of all `H_i`. Going from vertex to vertex along the finite tree, one sees that each element of each `H_i` has a positive power in `C`. `C` is amenable. By Lemma 2 there is an order on `H` that has Conrad's property on `C`, and by Lemma 1 it has this property on every `H_i`.

Choose finite sets `S_i` in `H_i`, whose union generates `H`, and a `k >= 1` such that `s^k` is in `C` for all `s` in them. Not all `s` are 1. For `s != 1` let `|s|` be the one of `s, s^-1` that is greater than 1. Let `c` be the largest of the elements `|s|^k`. It is in `C`, so in all `H_i`. Let `D_i` and `τ_i: D_i -> R` be as in Step 3 for `H_i` and `c`. Then `S_i` is contained in `D_i`, since `1 < |s| <= |s|^k <= c`.

Let `e` be an edge between `v_i` and `v_j`, with stabilizer `H_e`, the intersection of `H_i` and `H_j`. By Step 3, `D_i ∩ H_e = D_j ∩ H_e =: D_e`, and `τ_i = τ_j` on `D_e`. As `D_e` is the intersection of `D_i` with `H_e`, the normal form in amalgams shows that the `D_i` generate in `H` the amalgam of the `D_i` along the `D_e`. The `S_i` lie in it, so it is all of `H`. Hence the `τ_i` define a homomorphism `τ: H -> R` with `τ(c) = 1`. Its image is finitely generated, torsion-free and not 0. So `H` maps onto `Z`.

## The example of the two Klein bottles

As complex numbers, the translations of `A` are `Z[i]`, with `a^2 = 1`, `v = i`, and those of `B` are `rZ[i]` with `r = (3+4i)/5 = (2+i)/(2-i)`, `b^2 = r`, `w = ri`. The intersection is `L = (2+i)Z[i]`, of index 5 in both, with the basis `2+i = r(2-i)` and `i(2+i) = r(1+2i)`. So `a^4 v = b^4 w^-1` and `a^-2 v^2 = b^2 w^2`, as in the presentation. `L` has index 10 in `A` and in `B`, so `K` is not amenable and contains free groups. An element of finite order would be conjugate into `A` or `B`, which are torsion-free. In the abelianization `2v = 2w = 0`, so rationally `4a = 4b` and `-2a = 2b`, so `a = b = 0`: it is finite. `K` acts on the plane through `A` and `B`, which agree on `L`, and on the Bass--Serre tree; the stabilizers of the vertices of the tree act on the plane properly and cocompactly. So the action on the product is proper and cocompact.

## Edge groups of infinite index

For the example in the claim: every matrix of `SL_2(Z)` is induced by an automorphism of `H` that fixes `z`. `H/<z>` has finite coinvariants under `M`, since 1 is not an eigenvalue, and `z` is a commutator. So the abelianization of `A` is `<t>` times a finite group, and in `K` also `t_A = z_B` is a commutator; the same holds for `t_B`. So `K` has finite abelianization. The eigenvector `f: H/<z> = Z^2 -> R` is injective, as `μ` is irrational. So `s -> μ^n s + f(h)` fixes 0 exactly for `h` in `<z>`, and the stabilizer of 0 is `<z, t> = Z^2`. It is relatively convex: order `A` first by the image of 0, then by any order on the stabilizer.
