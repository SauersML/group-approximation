---
rg: 2
id: op-few-touches-means-bounded-traffic-proof
kind: route
title: Carry one tile around each cycle and go back, and lead the outflow of a large cube around the cube
target: op-few-touches-means-bounded-traffic
requires: [op-crowds-on-lines-planes-trees-and-products]
---

`d ≥ 2` is fixed. A cell is *white* if the sum of its coordinates is even. For a cell `x` let `|x|` be the sum of the absolute values of its coordinates. A walk of the hole has a *result*: the permutation `g` such that what was at `v` before is at `g(v)` afterwards. Here the hole is counted as an item too. If a walk with the result `g` is followed by one with the result `h`, the result is `h ∘ g`. A single slide is a transposition, and it changes the colour of the place of the hole. So a walk between two white cells has an even result.

Let `ρ` be a permutation of a set of cells `Ω`. We say that `ρ` has *load at most* `m` *in* `Ω` if for every `x` with `ρ(x) ≠ x` there is a path from `x` to `ρ(x)` in `Ω` such that every cell lies on at most `m` of these paths. If we have walks instead of paths and count how often they pass a cell, we can leave out loops, and the numbers do not grow. We always take `m ≥ 1`.

## 0. Part 1 and the corollaries

*Part 1.* In a passage with the result `π` the tile that starts at `x` comes to rest at `π(x)`, so it makes finitely many slides. Its places form a walk from `x` to `π(x)`; leave out loops. A tile comes to a cell `v` only when the hole leaves `v`. The hole comes from infinity and goes to infinity. So it comes to `v` as often as it leaves `v`, and each time `v` is touched. So at most `n/2` times a tile comes to `v`. Together with the tile that starts at `v` at most `n/2 + 1` tiles are ever at `v`. ∎

*Corollary 1.* Take shortest paths. If `v` lies on the path of `x`, then `|v − x| ≤ r`, and there are at most `(2r+1)^d` such `x`. In the example take the straight path between the two cells for both tiles of a pair. The segments from `4^k` to `2 · 4^k` are disjoint, so each cell lies on at most two of these paths and on the path of one tile that stays. The statement on translations is Theorem 3 of op-crowds-on-lines-planes-trees-and-products. ∎

*Corollary 2.* Let `x` have coordinates between `−R` and `R`. If its path stays in the cube `Q` of all cells with coordinates between `−2R` and `2R`, then more than `|π(x) − x|` of its cells are in `Q`. If it leaves `Q`, then more than `R` of its cells are in `Q`. So the sum is at most the number of all pairs of a path and a cell of `Q` on it, and this is at most `m · (4R+1)^d`. For the quarter turn `|π(x) − x|` is at least the largest absolute value of a coordinate of `x`. For the reflection `(a, b) ↦ (−a, b)` it is `2|a|`, for the reflection `(a, b) ↦ (b, a)` it is `2|a − b|`, and for the half turn it is `2|x|`. In these cases the sum is at least `c R³` with `c > 0`, and `m (4R+1)²` is smaller for large `R`. With another centre or a parallel line the permutation changes only by a translation, and Corollaries 1 and 3 apply. ∎

*Corollary 3.* Join the path from `x` to `π(x)` and the path from `π(x)` to `π'(π(x))`. Then every cell lies on at most `m + m'` of the new walks. For `π^{−1}` use the paths backwards. By Corollary 1 the group contains `W(Z^d)`. It is larger: for `d > 2` take the example of Corollary 1 on the first axis. ∎

It remains to prove part 2.

## 1. The tour

**Blocks.** A *block* is a set `4z + {0, 1, 2, 3}^d`, `z ∈ Z^d`. Two blocks are neighbours if some cell of one is a neighbour of a cell of the other. The translations that carry blocks to blocks keep the colours. Let `U` be a block or the union of two neighbouring blocks.

**1.1.** *There is a number `c_0`, which depends only on `d`, such that for any two white cells `p, p' ∈ U` every even permutation `g` of `U` with `g(p) = p'` is the result of a walk of the hole in `U` from `p` to `p'` with at most `c_0` slides.*

*Proof.* The graph `U` is 2-connected, it is not a cycle, it has more than 7 vertices, and its edges join white and black cells. By Wilson's theorem all even permutations of `U ∖ {p}` are results of closed walks from `p`. Let `g_0` be the result of any walk in `U` from `p` to `p'`. It is even. So `g_0^{−1} g` is even and fixes `p`. Take a closed walk with this result, and then the walk with the result `g_0`. Up to translations there are only finitely many `U`, `p`, `p'` and `g`. ∎

**The setting.** Let `Ω` be a finite union of blocks, such that one can get from each block in `Ω` to every other through neighbouring blocks in `Ω`. Choose four different cells `p, q, r, r'` in the block `{0, 1, 2, 3}^d`, with `p` white. For a block `b` let `p_b, q_b, r_b, r'_b` be the corresponding cells. We call all these cells in `Ω` *special*.

**1.2.** *Let `ρ` be an even permutation of `Ω` that fixes all special cells and has load at most `m` in `Ω`. Let `b_0` be a block in `Ω`. Then `ρ` is the result of a closed walk of the hole in `Ω` from `p_{b_0}` that touches each cell at most `C_1 m` times, where `C_1` depends only on `d`.*

*Proof.* We use two kinds of steps.

- For neighbouring blocks `b, b'`: `τ_{bb'} = (p_b p_{b'})(q_b q_{b'})(r_b r_{b'})(r'_b r'_{b'})`. The hole goes from `p_b` to `p_{b'}` and takes the items at `q_b, r_b, r'_b` with it.
- For a cell `x` in `b` that is not special: `χ_x = (q_b x)(r_b r'_b)`. The hole is at `p_b` before and after it. The tile that it carries at `q_b` is exchanged with the item at `x`.

Both are even. So by 1.1 each step can be done by at most `c_0` slides in `b ∪ b'` or in `b`.

*The tour.* Take a spanning tree of the graph of the blocks in `Ω`, and a closed walk from `b_0` around the tree that uses each edge of the tree once in each direction. For each step of this walk from `b` to `b'` do `τ_{bb'}`. For each cycle `(x_1, …, x_k)`, `k ≥ 2`, of `ρ`, with `ρ(x_i) = x_{i+1}` and `x_{k+1} = x_1`, insert a *loop* when the walk is for the first time in the block `b` of `x_1`: do `χ_{x_1}`. Then follow the paths from `x_1` to `x_2`, from `x_2` to `x_3`, …, from `x_k` to `x_1`. Whenever the path goes from a block to another one, do the step `τ`. Whenever the end `x_{i+1}` of a path is reached, do `χ_{x_{i+1}}`. In particular `χ_{x_1}` is done once more at the end. Now the hole is in the block `b` again. Then go the whole way of this loop back, with the same steps `τ` in the opposite order, but without the steps `χ`.

*The result.* Let the steps be `s_1, s_2, …, s_N`, and let `G_i` be the product of those of the steps `s_1, …, s_i` that are of the kind `τ`, in this order. `G_N` is the identity: `τ_{bb'} = τ_{b'b}` is an involution, and by construction all steps of the kind `τ` cancel in pairs, first those in each loop and then those of the walk around the tree. So the result of all steps is the product of the permutations `G_i^{−1} χ G_i`, in the order of the tour, over all steps `s_i = χ` of the second kind. If the hole is in the block `b` after the step `s_i`, then `G_i` takes `q_{b_0}` to `q_b`, `r_{b_0}` to `r_b` and `r'_{b_0}` to `r'_b`, because each step `τ` takes the special cells of the present block to those of the next one. And `G_i` fixes all cells that are not special. So

`G_i^{−1} χ_x G_i = (q_{b_0} x)(r_{b_0} r'_{b_0})`.

For one loop we get, up to powers of `(r_{b_0} r'_{b_0})`, the exchanges of `q_{b_0}` with `x_1`, then with `x_2`, …, then with `x_k`, then with `x_1` again. The item at `x_i` goes to `q_{b_0}` and by the next exchange to `x_{i+1}`. The item at `q_{b_0}` goes to `x_1` by the first exchange and back by the last one. So the loop gives the cycle `(x_1, …, x_k)`. The exchange `(r_{b_0} r'_{b_0})` commutes with all of this. It occurs `k + 1` times for each cycle of length `k`. The sum of the numbers `k + 1` over all cycles has the parity of `ρ`, so it is even. So the result of the tour is `ρ`.

*Counting.* Let `v` be a cell in the block `b`. It is touched only in steps `τ` that begin or end in `b` and in steps `χ_x` with `x ∈ b`, and at most `c_0` times in each of them. The walk around the tree has at most `4d` steps that begin or end in `b`. The paths pass the `4^d` cells of `b` at most `4^d m` times altogether, and each time there are at most two steps of the path from or to another block. As each loop is gone forward and back, these are at most `4 · 4^d m` steps. And there are at most `2 · 4^d` steps `χ_x` with `x ∈ b`. So `C_1 = c_0 (4d + 6 · 4^d)` is enough. ∎

## 2. All cells may move

**2.1 (first return).** Let `λ` be a permutation of a finite set `Ω`, and `T ⊆ Ω`. Let `λ_T` be the permutation that fixes all points in `T`, and that takes `x ∉ T` to `λ^j(x)` with the smallest `j ≥ 1` such that `λ^j(x) ∉ T`. Then `λ' = λ ∘ λ_T^{−1}` has the following properties.

- *If `z ∉ T` and `λ'(z) ≠ z`, then `λ'(z) ∈ T`.* For let `z = λ_T(x) = λ^j(x)`. Then `λ'(z) = λ(x)`. If `j = 1`, this is `z`, and if `j ≥ 2`, it is in `T`.
- *If `λ` has load at most `m` in `Ω`, then `λ_T` has load at most `m` and `λ'` has load at most `2m`.* For `λ_T` join the paths from `x` to `λ(x)`, …, to `λ^j(x)`. Each of the given paths is used at most once in this way. For `λ'` and `z ∈ T` we have `λ'(z) = λ(z)` and take the given path. For `z ∉ T` as above with `j ≥ 2` go from `z = λ^j(x)` back to `λ(x)` along the given paths that begin at `λ(x), …, λ^{j−1}(x)`. These cells are in `T`, and each of these paths is used at most once in this way.

**2.2.** *Let `Ω` be as in Section 1, let `s ∈ Ω` be white, and let `ρ` be an even permutation of `Ω` that fixes `s` and has load at most `m` in `Ω`. Then `ρ` is the result of a closed walk of the hole in `Ω` from `s` that touches each cell at most `C_2 m` times, where `C_2` depends only on `d`.*

*Proof.* Let `b_0` be the block of `s`. A block has at least 16 cells, half of them white. So we can choose three disjoint sets of four cells in the block `{0, 1, 2, 3}^d`, each with a white cell, such that none of them contains the cell that corresponds to `s`. Let `T_1, T_2, T_3` be the sets of all corresponding cells in `Ω`. Let

`ρ_1 = ρ_{T_1}`,  `λ = ρ ∘ ρ_1^{−1}`,  `ρ_2 = λ_{T_2}`,  `ρ_3 = λ ∘ ρ_2^{−1}`.

So `ρ = ρ_3 ρ_2 ρ_1`. By 2.1 these permutations have loads at most `m`, `2m` and `4m`. All of them fix `s`. `ρ_1` fixes `T_1`, and `ρ_2` fixes `T_2`. And `ρ_3` fixes `T_3`: let `ρ_3(z) ≠ z` and `z ∉ T_2`. Then by the definition of `λ_{T_2}` the cell `w = λ^{−1}(z)` is in `T_2`, because otherwise `λ_{T_2}(w) = z` and `ρ_3(z) = λ(w) = z`. So `w ∉ T_1`, and `λ(w) = z ≠ w`. So by 2.1 for `ρ` and `T_1` we have `z = λ(w) ∈ T_1`. So `ρ_3` moves only cells in `T_1 ∪ T_2`.

*Parity.* Let `ω_1` be the identity or the exchange of two cells of `T_3` in `b_0`, and `ω_2` the identity or the exchange of two cells of `T_1` in `b_0`. Let `ρ'_1 = ω_1 ρ_1`, `ρ'_2 = ω_2 ρ_2 ω_1`, `ρ'_3 = ρ_3 ω_2`. Then `ρ = ρ'_3 ρ'_2 ρ'_1`, `ρ'_i` fixes `T_i` and `s`, and we can choose `ω_1` and then `ω_2` such that `ρ'_1` and `ρ'_2` are even. Then `ρ'_3` is even too. If we add short paths in `b_0`, the loads grow by at most 4. So they are at most `8m`.

*The walk.* For `i = 1, 2, 3` one after the other: let `p, q, r, r'` be the cells of `T_i` in the block `{0, 1, 2, 3}^d`, with `p` white. The permutation `κ_i = (s p_{b_0})(r_{b_0} r'_{b_0})` of `b_0` is even. By 1.1 at most `c_0` slides have this result, and they lead the hole from `s` to `p_{b_0}`. Then do the tour of 1.2 for `ρ'_i`. Then lead the hole back to `s` by slides with the result `κ_i`. As `ρ'_i` fixes all cells that `κ_i` moves, the result of these three parts is `κ_i ρ'_i κ_i = ρ'_i`. Altogether each cell is touched at most `3(8 C_1 m + 2 c_0)` times. ∎

## 3. Around a cube

For `R ∈ 4N`, `R ≥ 4`, let `Λ(R) = {x : −R ≤ x_i < R for all i}`. This is a union of blocks. Let `∂(R)` be the set of all cells outside `Λ(R)` with a neighbour in `Λ(R)`. It consists of `2d` *faces* with `(2R)^{d−1}` cells each.

**3.1.** *Let `e_1, …, e_N` and `f_1, …, f_N` be cells in `∂(R)`, such that no cell occurs more than `m` times among the `e_i` or more than `m` times among the `f_i`. Then, after a renumbering of the `f_i`, there are paths from `e_i` to `f_i` in `Λ(3R) ∖ Λ(R)` such that every cell lies on at most `C_3 m` of them, where `C_3` depends only on `d`.*

*Proof.* For a cell `e` in a face let `ν` be the unit vector that points away from the cube. The *ray* of `e` consists of the cells `e + tν`, `t = 0, …, 2R − 1`; we say that `e + tν` is over `e` at the *level* `t`. The rays of different cells in `∂(R)` are disjoint, and they lie in `Λ(3R) ∖ Λ(R)`.

*The plane, `d = 2`.* The cells of `Λ(R+t+1)∖Λ(R+t)` (defined in the same way for all integers) form a closed path `K_t`, and `e + tν ∈ K_t`. We have `N ≤ 8Rm`. So we can give each `i` one of the `2R` levels such that no level is given to more than `4m` numbers `i`. If `i` has the level `t`, go from `e_i` on its ray to `K_t`, then on `K_t` to the ray of `f_i`, and down to `f_i`. Each cell lies on at most one ray and on at most one `K_t`. So it lies on at most `2m + 4m` paths.

*Any `d ≥ 2`.* First we allow that the ways are divided into parts. So we consider flows: at each `e_i` there is the mass 1, and the mass may be divided and sent along paths. The load of a cell is the total mass that passes it. We show that we can send the mass from the `e_i` to the uniform distribution on `∂(R)` with load at most `19dm`. The same is true for the `f_i`. If we use the second flow backwards, we get a flow from the `e_i` to the `f_i` with load at most `38dm`. By the theorem on integral flows (with capacity `38dm` for each cell, and with a source and a sink that are joined to the cells as often as these occur among the `e_i` and the `f_i`) there is also such a flow in which nothing is divided. It consists of `N` paths, and perhaps closed ways, which we leave out.

(a) *Inside a face.* Let the face be `{x_1 = R}`; the others are treated in the same way and at the same time. Let the mass at each cell be at most `m`. Let `i ∈ {2, …, d}`, and let `ℓ` be a line of `2R` cells in the face in the direction `i`. For all `e, e' ∈ ℓ` and all levels `t` send the part `1/(2R)²` of the mass at `e` from `e` up to the level `t`, over the line `ℓ` to the ray of `e'`, and down to `e'`. Afterwards the mass is the same at all cells of `ℓ`. It is still at most `m`. The load of a cell is at most `m` for the ways up, `m` for the ways down, and `m` for the ways over `ℓ` at one level, because the mass on `ℓ` is at most `2Rm`. Do this for `i = 2, …, d`, one after the other. If the mass did not depend on `x_j` before a step, this remains so. So in the end the mass is the same at all cells of the face. The load is at most `3(d−1)m`.

(b) *Between faces.* Now let the mass at each cell of the face `Φ` be `δ_Φ ≤ m`. From each face `Φ` send the mass `δ_Φ/2d` per cell to each of the other faces, in such a way that it is uniform there. Then all cells of `∂(R)` have the same mass. For two faces that are not opposite, say `{x_1 = R}` and `{x_2 = R}`, we do this as follows. Let `δ` be the mass per cell that is to be sent. For all `a, a'` with `−R ≤ a, a' < R`, all `y = (x_3, …, x_d)` and all levels `t` send the mass `δ/(2R)²` along

`(R, a, y) → (R+t, a, y) → (R+t, R+t, y) → (a', R+t, y) → (a', R, y)`,

each time on a straight line. The load is at most `4δ`: at most `δ` for each of the four straight pieces. For opposite faces go through a third face. So each of the at most `2d(2d−1)` pairs of faces needs a load of at most `8m/2d`, together at most `16dm`. ∎

## 4. Part 2 of the theorem

Let `π` be a permutation of `Z^d` with traffic at most `m`, and let `P_x` be paths from `x` to `π(x)` such that every cell lies on at most `m` of them.

**4.1 (finite pieces).** We choose numbers `R_0 < R_1 < R_2 < …` in `4N` and write `Λ_k = Λ(R_k)`, `Λ_{−1} = ∅`. Let `A_k` be the set of all `x` such that `P_x` meets `Λ_k`. This set is finite. We choose `R_0 = 4` and `R_{k+1} ≥ 3R_k + 8` so large that `P_x ⊆ Λ_{k+1}` for all `x ∈ A_k`. Then

`Λ_k ⊆ A_k ⊆ Λ_{k+1}`, `Λ_k ⊆ π(A_k) ⊆ Λ_{k+1}` and `A_k ⊆ A_{k+1}`.   (1)

Let `Y_k = π(A_k) ∖ A_k` and `X_k = A_k ∖ π(A_k)`. These sets have the same size, and by (1) they are disjoint from `Λ_k`. For `y ∈ Y_k` the path `P_{π^{−1}(y)}` meets `Λ_k` and ends outside at `y`. Let `e(y)` be the first cell after its last visit to `Λ_k`. For `x ∈ X_k` the path `P_x` begins outside and meets `Λ_k`. Let `f(x)` be the last cell before its first visit to `Λ_k`. All cells `e(y)` and `f(x)` are in `∂(R_k)`, and each cell is `e(y)` for at most `m` elements `y` and `f(x)` for at most `m` elements `x`. By 3.1 there are a bijection `φ : Y_k → X_k` and paths from `e(y)` to `f(φ(y))` in `Λ(3R_k) ∖ Λ_k` with at most `C_3 m` of them through each cell. Let

`π_k(x) = π(x)` for `x ∈ A_k`,  `π_k(y) = φ(y)` for `y ∈ Y_k`,  `π_k(z) = z` for all other `z`.

This is a permutation of `Z^d` that moves only cells in `Λ_{k+1}`. For `x ∈ A_k` let `Q^k_x = P_x`. For `y ∈ Y_k` let `Q^k_y` be the walk from `y` backwards along `P_{π^{−1}(y)}` to `e(y)`, then to `f(φ(y))`, then backwards along `P_{φ(y)}` to `φ(y)`. So

*for `y ∈ Y_k` the walk `Q^k_y` does not meet `Λ_k`; all walks `Q^k_x` with `x ∈ A_k ∪ Y_k` lie in `Λ_{k+1}`; and together they pass each cell at most `M = (3 + C_3) m` times.*   (2)

**4.2 (even pieces).** Let `w_i = (i, 0, …, 0)`, `s_k = w_{R_{k+1}}`, and let `B_k` be the block that contains `s_k`. It lies outside of `Λ_{k+1}` and has a neighbouring block in `Λ_{k+1}`. Let `c_k = (R_{k+1}, 1, 0, …, 0)` and `c'_k = (R_{k+1}+1, 1, 0, …, 0)`. These are two neighbouring cells in `B_k`. Let `π̃_k = π_k` if `π_k` is even, and `π̃_k = (c_k c'_k) π_k` if `π_k` is odd. Let `π̃_{−1}` be the identity and `A_{−1} = Y_{−1} = ∅`. So all `π̃_k` are even. Let

`ρ_k = π̃_k ∘ π̃_{k−1}^{−1}` and `Ω_k = (Λ_{k+1} ∖ Λ_{k−1}) ∪ B_k`.

*`ρ_k` is even. It fixes all cells outside of `Ω_k`, the cell `s_k`, and all cells `w_i` with `i ≥ R_{k+1}`. In `Ω_k` it has load at most `6M`.*

*Proof.* For `k ≥ 1`, `π̃_{k−1}` moves only cells in `Λ_k` and perhaps `c_{k−1}, c'_{k−1} ∈ Λ_{k+1} ∖ Λ_k`. `π̃_k` moves only cells in `Λ_{k+1}` and perhaps `c_k, c'_k ∈ B_k`. None of these cells is a `w_i` with `i ≥ R_{k+1}`. Now let `z` be a cell and `w = π̃_{k−1}^{−1}(z)`. If `k ≥ 1` and `w ∈ A_{k−1}`, then `z = π(w)`, and as `A_{k−1} ⊆ A_k`, also `ρ_k(z) = π̃_k(w) = π(w) = z`. This is so for all `z ∈ Λ_{k−1}`, by (1). So let `w ∉ A_{k−1}` and `ρ_k(z) ≠ z`. We go from `z` to `w` and then to `π̃_k(w) = ρ_k(z)`.

- From `z` to `w`: if `w ∈ Y_{k−1}`, take `Q^{k−1}_w` backwards. By (2) it does not meet `Λ_{k−1}` and lies in `Λ_k`. If `w` is `c_{k−1}` or `c'_{k−1}`, take the edge between these two cells, if it is needed. Otherwise `z = w`.
- From `w` to `π̃_k(w)`: if `w ∈ A_k`, take `P_w`. It does not meet `Λ_{k−1}`, because `w ∉ A_{k−1}`, and it lies in `Λ_{k+1}`. If `w ∈ Y_k`, take `Q^k_w`. If `w` is `c_k` or `c'_k`, take the edge between these two cells, if it is needed. Otherwise `π̃_k(w) = w`.

So all these walks lie in `Ω_k`. By (2) they pass each cell at most `2M + 4 ≤ 6M` times. ∎

**4.3 (the passage).** A permutation `σ` of `Z^d` describes a full board: the tile `x` is at `σ(x)`. For `j ≥ 0` let `σ[j]` be the board with a hole in which the hole is at `w_j` and the tile that `σ` puts at `w_i` is at `w_{i+1}`, for all `i ≥ j`; all other tiles are as in `σ`. If the hole goes from `w_j` to `w_{j+1}`, we get `σ[j+1]` from `σ[j]`, and back in the opposite direction.

The hole comes in from infinity along `…, w_{j+1}, w_j, …` until it is at `s_0 = w_{R_1}`. The board is now `π̃_{−1}[R_1]`. For `k = 0, 1, 2, …` do the following.

- *Stage `k`.* The board is `π̃_{k−1}[R_{k+1}]`, with the hole at `s_k`. The set `Ω_k` is a union of blocks as in Section 1, because `d ≥ 2`. The cell `s_k` is white, because `R_{k+1}` is divisible by 4. By 2.2 and 4.2 the hole can make a closed walk from `s_k` in `Ω_k` with the result `ρ_k` that touches each cell at most `6 C_2 M` times. As `ρ_k` fixes all `w_i` with `i ≥ R_{k+1}`, the board is now `π̃_k[R_{k+1}]`.
- The hole goes along the cells `w_i` from `w_{R_{k+1}}` to `w_{R_{k+2}} = s_{k+1}`. The board is now `π̃_k[R_{k+2}]`.

*Few touches.* Let `v` be a cell and `j ≥ 0` the smallest number with `v ∈ Λ_j`. If `v ∈ Ω_k`, then `v ∉ Λ_{k−1}`, so `k ≤ j`, and `v ∈ Λ_{k+1} ∪ B_k ⊆ Λ_{k+2}`, so `k ≥ j − 2`. So `v` is touched in at most three stages. Apart from the stages `v` is touched at most twice when the hole comes in and at most twice when it goes out along the cells `w_i`. So `v` is touched at most `18 C_2 M + 4` times, and this is at most `C_d m` for a number `C_d` that depends only on `d`.

*The result.* So the hole visits each cell only finitely often, and it goes to infinity. Let `x` be a tile. For all large `k` we have `x ∈ Λ_k ⊆ A_k`, so `π̃_k(x) = π(x)`, and `π(x)` is not a cell `w_i` with `i ≥ R_{k+1}`. So after stage `k` the tile `x` is at `π(x)`, and from some time on this cell is not touched any more. So the result of the passage is `π`. ∎
