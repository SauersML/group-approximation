---
rg: 2
id: no-program-finds-invariant-random-tilings-proof
kind: route
title: Let a computation run upwards in the horoballs of PSL_2(Z); amenability of the cusp group gives the measure, and finite volume makes it a probability
target: no-program-finds-invariant-random-tilings
requires: [one-computable-action-covers-all-computable-actions, decidable-domino-on-a-one-ended-nonamenable-group]
---

`G = PSL_2(R)` acts on the upper half plane `H^2`. All tilings are edge to edge: two tiles meet in whole edges or in vertices, and a list says which pairs of edge labels may be glued. Tiles are moved by elements of `G`.

## 1. Two tiles

The tile `F` is the part of the usual fundamental domain of `PSL_2(Z)` below height 2: `|Re z| <= 1/2`, `|z| >= 1`, `Im z <= 2`. It has five edges: the *top* from `-1/2 + 2i` to `1/2 + 2i`, on a horocycle; the left and the right side; and the two halves of the arc on `|z| = 1`, which meet at `i`. The tile `B` is the rectangle `0 <= Re z <= 2`, `2 <= Im z <= 4`. It has five edges too: the *top* from `4i` to `2 + 4i`; two *bottom* edges, from `2i` to `1 + 2i` and from `1 + 2i` to `2 + 2i`; and the left and the right side. (`B` is the well-known binary tile.) The tops of `F` and of `B` and the bottom edges of `B` all have length 1/2.

Permitted pairs: a top (of `F` or `B`) with a bottom edge of `B`; the right side of `B` with the left side of `B`; the right side of `F` with the left side of `F`; one half of the arc with the other half.

**Lemma 1.** *Every tiling contains a tile `B`. If it contains `B` itself in the position above, then `Im z >= 2` is a union of rows `R_0, R_1, ...` of tiles `B`, where `R_r` fills `2^(r+1) <= Im z <= 2^(r+2)`.*

*Proof.* On the top of a tile `F` there is a tile `B`. To the right and to the left of `B` there are the tiles `B + 2` and `B - 2`, and so on; this is the row `R_0`. On the top of each tile of `R_0` there is a tile `B`, moved by a map `z -> 2z + c`. These tiles are the row `R_1`, and so on. ∎

## 2. The computation

Let `U_1, ..., U_m` be disjoint closed unit squares in `R^2` with integer corners, and `f_i(x) = M_i x + b_i` affine maps with rational coefficients. A point `x_0` is *immortal* if there are `i_0, i_1, ...` such that `x_r` is in `U_(i_r)` and `x_(r+1) = f_(i_r)(x_r)` for all `r >= 0`. No program can decide whether there is an immortal point (J. Kari, *On the undecidability of the tiling problem*, SOFSEM 2008, LNCS 4910, Section 2, from a theorem of P. Hooper on Turing machines). The squares have to be disjoint with their sides; for this use only even digits in Kari's encoding of the tape.

Now give colours to `B`. These are Kari's tiles with input and output exchanged. A coloured tile is given by a number `i`, corners `v`, `v'` of `U_i` on the two bottom edges, a corner `u` of some `U_j` on the top, and vectors `c`, `c'` in a finite set `C_i`, with

    f_i((v + v')/2) + c = u + c'.        (1)

The left side has the colour `(i, c)` and the right side `(i, c')`. Edges of tiles `B` may be glued only if their colours agree. The top of `F` has no colour and may be glued to every bottom edge. Let `q` be a common denominator of all coefficients. `C_i` is the set of all vectors with coordinates in `Z/(2q)` and absolute value at most `1 + s`, where `s` is the largest sum of absolute values in a row of `M_i`. So we have a finite set `P_f` of tiles, and a program finds it.

**Lemma 2.** *If `P_f` admits a tiling, there is an immortal point.*

*Proof.* By Lemma 1 there are rows `R_0, R_1, ...`. In `R_r` all tiles have the same number `i_r`, since neighbours share it. Let `N >= 1`, and take any tile in `R_N`. For `r <= N` let `J_r` be the block of the `2^(N-r)` tiles of `R_r` that lie below it (for `r = N` the tile itself). Let `x_r^N` be the mean value of the colours of the bottom edges of the tiles in `J_r`. It is in `U_(i_r)`, since this is a convex set that contains its corners. Add (1) over the tiles in `J_r`. The vectors on inner sides cancel, and the tops of `J_r` are the bottom edges of `J_(r+1)`. So for `r < N`

    | f_(i_r)(x_r^N) - x_(r+1)^N | <= const / 2^(N-r).

Choose a sequence of numbers `N` for which `x_r^N` converges to some `x_r` for every `r`. Then `x_r` is in `U_(i_r)` and `f_(i_r)(x_r) = x_(r+1)`. ∎

**Lemma 3.** *Let there be an immortal point. Then the half plane `Im z >= 2` has a tiling by coloured tiles `B` in which the ends of the bottom edges in the lowest row are the points `n + 1/2 + 2i`, `n` in `Z`.*

*Proof.* First choose the rows without colours. Number the bottom edges of `R_0` from left to right by the integers, and let the tile number `k` have the bottom edges `2k - 1` and `2k`. Place `R_1` such that the top of the tile number `k` is its bottom edge number `k` and its tiles have the bottom edges `2k - 1` and `2k`, and so on. (Most tilings have no such numbering in all rows, but we need only one.) Let `x_r`, `i_r` be as above. Give the bottom edge number `k` in `R_r` the colour `v_k = [k x_r] - [(k-1) x_r]`, where `[ ]` rounds down each coordinate. A coordinate of `x_r` is between two neighbouring integers `n` and `n + 1` that belong to `U_(i_r)`, so the coordinate of `v_k` is `n` or `n + 1`, and `v_k` is a corner of `U_(i_r)`. Let `y = x_(r+1) = f_i(x_r)`, `i = i_r`, and write `x` for `x_r`. The right side of the tile number `k` gets the vector

    c_k = M_i [2k x]/2 + k b_i - [k y].

Then `c_k - c_(k-1) = f_i((v_(2k-1) + v_(2k))/2) - ([k y] - [(k-1) y])`, and this is (1). Since `M_i (2k x)/2 + k b_i = k y`, we have `c_k = {k y} - M_i {2k x}/2` with the fractional parts `{ }`. So `c_k` is in `C_i`. ∎

## 3. The measure

**Lemma 4.** *If there is an immortal point, there is a `G`-invariant probability measure on the tilings by `P_f`.* (For one tile without colours, L. Bowen, C. Holton, C. Radin and L. Sadun have such a random tiling, https://arxiv.org/abs/math/0302056, Section IV.)

*Proof.* Let `Λ = PSL_2(Z)` and `H = {Im z >= 2}`. The sets `λH` are disjoint for different cosets `λ Λ_∞`, where `Λ_∞` is the stabilizer of `H`; it consists of the maps `z -> z + n`. The images of `F` under `Λ` tile the complement of the interiors of all `λH`, with permitted pairs of edges.

Let `L` be the set of all tilings of `H` as in Lemma 3. It is compact, not empty, and invariant under `Λ_∞`. Since `Λ_∞` is infinite cyclic, hence amenable, there is a `Λ_∞`-invariant probability measure `ν` on `L`. Now tile every horoball `λH` at random by `λ` times a tiling with distribution `ν`, independently for different horoballs. This does not depend on the choice of `λ` in its coset, since `ν` is invariant under `Λ_∞`. Together with the images of `F` we obtain a random tiling of `H^2`, and its distribution `P_0` is invariant under `Λ`. So the distribution of `gT`, `T` with distribution `P_0`, depends only on the coset `gΛ`. Choose `gΛ` at random by the invariant probability measure on `G/Λ`, which exists because `Λ` is a lattice. The distribution of `gT` is invariant under `G`. ∎

*Proof of Theorem 1.* By Lemmas 2 and 4 three things are equivalent: `f` has an immortal point; `P_f` admits a tiling; there is an invariant probability measure on the tilings by `P_f`. No program decides the first. ∎

## 4. Surface groups

Let `Γ` be the fundamental group of a closed orientable surface of genus at least 2, as a discrete subgroup of `G` with compact quotient, `D` a compact convex fundamental polygon, and `S` the finite set of all `s` in `Γ` such that `D` and `sD` have a side in common. For a tiling `T` by `P_f` look at the *picture* `γ^-1 T ∩ D`: a graph with labels, drawn in `D`. We call `T` *general* if no vertex of `T` is on a side of a polygon `γD`, no corner of a `γD` is on an edge of `T`, and edges of `T` cross the sides of the polygons `γD` transversally. Two pictures are equal if a homeomorphism of `D` that maps each side to itself and preserves orientation carries one to the other with all labels. For general tilings only finitely many pictures occur, since there are bounds for the number of tiles that meet `D` and for the number of crossings.

These bounds do not depend on `f`, because `f` changes only the colours of the tiles.

*The finite rule `X_f` on `Γ`.* Its colours are all plane graphs in `D` with labels, up to these bounds, whether they come from a tiling or not. Vertices are marked, also those with only two edges, and each edge carries the labels of both sides. A picture may be empty, if `D` lies inside a tile. A colouring `w` gives a picture `w(γ)` to every `γ` in `Γ`; we put it into `γD`. There is a number `ρ`, again independent of `f`, such that every tile of a tiling that meets `D` lies in the interior of the union of the `γD` with `|γ| <= ρ`. The rule says:

1. On the common side of `γD` and `γsD` the two pictures have the same crossing points, in the same order, with the same labels.
2. Every face that meets `γD` is, after gluing the pictures at distance at most `ρ` from `γ`, an open disc whose closure is a closed disc in the interior of the glued region, and its boundary has the edges of a tile of `P_f` in the right cyclic order. At every edge the pair of labels is permitted.
3. At every vertex the angles of the tiles that meet there have the sum `2π`.

A program can write down this rule, if `P_f` is given: only finitely many angles occur (`π/2`, `π` and `π/3`).

*If `X_f` is not empty, then `P_f` admits a tiling.* Glue the pictures of `w`. We obtain a decomposition of a plane into closed discs. Replace each disc by the tile whose name it has. Permitted edges fit together: the tops of `F` and `B` have their tile below the horocycle, and the bottom edges of `B` above. By 3 we obtain a hyperbolic metric on the plane, and it is complete because there are finitely many tiles, all compact. So this is `H^2` with a tiling by `P_f`.

*If there is a `G`-invariant probability measure `P` on the tilings, then `X_f` has a `Γ`-invariant one.* For a fixed tiling `T` the set of all `g` in `G` for which `gT` is not general has measure zero: it is a countable union of sets, each given by one of the conditions that a certain point is on a certain curve, or that two certain curves are tangent or have an arc in common. By invariance and Fubini `P`-almost every tiling is general. For a general `T` let `w_T(γ)` be the picture `γ^-1 T ∩ D`. Then `w_T` is in `X_f`, and `w_(ηT)(γ) = w_T(η^-1 γ)` for `η` in `Γ`. So the image of `P` under `T -> w_T` is a `Γ`-invariant probability measure on `X_f`.

*Proof of Theorem 2.* With Section 3: `f` has an immortal point if and only if `X_f` is not empty, and if and only if `X_f` has an invariant probability measure. This proves the theorem for `Γ`. Now let `Γ` be a subgroup of a finitely generated group `K`. The same forbidden patterns give a finite rule on `K`, and this has an invariant probability measure if and only if `X_f` has one ([proof of Theorem 3](one-computable-action-covers-all-computable-actions-proof.md), "Subgroups"; amenability is used there only for the last step, which we do not need). ∎

## 5. Theorem 3

In this section the letters have the meaning that they have on the page on squeezed groups, not that of Sections 1 to 4.

*Virtually free groups.* Let `L` be a free subgroup of finite index in `U`, with representatives `t_1, ..., t_q` of the cosets `L t`. A colouring `x` of `U` is the same as the colouring `l -> (x(l t_1), ..., x(l t_q))` of `L`, and in this way a finite rule on `U` becomes a finite rule on `L`. If `μ` is an `L`-invariant probability measure on its system, then the mean value of the measures `gμ`, one `g` from each coset `gL`, is `U`-invariant. So `U` has an invariant measure if and only if `L` has one, and this is decidable by Theorem 3 of the [page on universal actions](one-computable-action-covers-all-computable-actions.md). The proof of that theorem gives one program for free groups of all ranks, so there is one program for all `U`, if `U` is given as an explicit virtually free group (Section 5 of the [proof page on squeezed groups](decidable-domino-on-a-one-ended-nonamenable-group-proof.md)).

*The other group.* On that page a group `G` is squeezed between two chains of virtually free groups, `E_0 -> E_1 -> ... -> G -> ... -> W_1 -> W_0`, and each step settles one question. We only add more questions to the list. Let `π: G -> Q` be a homomorphism onto `Q`. If `x` keeps a rule list on `Q`, then `x π` keeps it on `G`, and `h (x π) = (π(h) x) π` for `h` in `G`. So a `Q`-invariant probability measure on the system on `Q` gives a `G`-invariant one on the system on `G`. Now let the next question be whether the rule list `D` has an invariant measure. As in item 3 of the construction there, choose a virtually free group `U` strictly between the two present groups `E'` and `W'`, and ask the program for `U`. If there is an invariant measure, let `U` be the new lower group; then `G`, which is mapped onto `U`, has one too. If there is none, let `U` be the new upper group; then `G`, which is an image of `U`, has none, because it could be pulled back to `U`. The rest of the construction does not change. So the group obtained has all the properties stated there, and its measured domino problem is decidable. ∎

## 6. The corollaries

*Corollary 1.* This is Theorem 2 of the [page on universal actions](one-computable-action-covers-all-computable-actions.md), for the class of actions with an invariant probability measure: a universal computable member exists only if a program can list the rules that have such a measure. The rules that have none can always be listed. So there would be a program that decides.

*Corollary 2.* Let `R` be a finite rule on `Γ`, given by forbidden patterns on a finite set `K` that contains 1. For an action of `Γ` on a finite set `V` and a colouring of `V`, the share of broken places is the share of all `v` in `V` such that the colours of the points `k^-1 v`, `k` in `K`, form a forbidden pattern. Let `e(R)` be the infimum of this share. For an invariant probability measure `μ` on all colourings of `Γ` let `e(μ)` be the probability that the restriction to `K` is a forbidden pattern.

`e(R)` *is the minimum of all `e(μ)`.* A coloured finite action gives an invariant measure with `e(μ)` equal to its share. Conversely, surface groups have property MD (Burton and Kechris, https://arxiv.org/abs/1611.07921v5, Section 5, page 27, with a theorem of Bowen and Tucker-Drob): on a probability space without atoms, the actions that factor through a finite group are dense among all measure-preserving actions. Take the product of `μ` with `[0,1]`, on which `Γ` does nothing. So for every `ε > 0` there is a measure-preserving action that factors through a finite group, with a colouring, for which a forbidden pattern on `K` has probability at most `e(μ) + ε`. This is a mean value over finite orbits, so on one of them the share of broken places is at most `e(μ) + ε`. The minimum exists since the set of measures is compact.

*Consequences.* `e(R) = 0` if and only if there is an invariant probability measure with `e(μ) = 0`, that is, one on the system of `R`. A program can approximate `e(R)` as well as one wants: from above by trying finite actions, and from below by the linear programs for colourings of balls in the proof of Theorem 3 of the page on universal actions. Here the balls contain `K`, forbidden patterns are allowed, and the probability of a forbidden pattern on `K` is to be minimized. By compactness their values converge to the minimum. But by Theorem 2 no program decides whether `e(R) = 0`.

*The example.* Take only the two tiles `F` and `B` without colours, and let `X_0` be the rule on `Γ` made from them as in Section 4. By Section 3 (every horoball can be tiled) it has an invariant probability measure, so `e = 0`. Suppose that a colouring in `X_0` has a finite orbit. Then it is fixed by a subgroup `Δ` of finite index in `Γ`. Choose one drawing for each picture, with equally spaced crossing points on each side. Then `Δ` maps the glued tiling to itself, with finitely many orbits of tiles. It acts freely on the tiles, because an element that maps a compact disc to itself has finite order, and `Γ` has no torsion. A tile `F` exists in it: if not, let `β` be the number of orbits of tiles `B`; each tile has one top and two bottom edges, and every bottom edge is glued to a top, so `β = 2β`, which is false. Above a tile `F` there is a tile `B` in a row that has only tiles `F` below it. (The bottom edges of a row are glued to tops; if one of them is glued to a `B`, then by Lemma 1 all are.) Say that this row has level 0, the row above it level 1, and so on. The level is invariant under `Δ`, and it takes infinitely many values. This contradicts that there are finitely many orbits. So no colouring in `X_0` has a finite orbit, and no colouring of a finite action keeps the rule at every place. ∎
