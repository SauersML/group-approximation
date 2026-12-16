---
rg: 2
id: op-one-hole-need-disturb-no-cell-often-proof
kind: route
title: Walk only to new cells, go back on your own trail, and cut time into pieces that hardly overlap
target: op-one-hole-need-disturb-no-cell-often
requires: [op-one-free-square-makes-every-domino-floor, op-frozen-domino-floors-keep-all-but-one-line, op-domino-floors-of-a-strip-carry-one-number]
---

We use the words of the claim. For a floor `N`, with or without a hole, `N(x)` is the partner of the cell `x`. In a move from `s` through `t` to `s'` the cell `t` is a neighbour of `s`, and `s'` is the partner of `t`. The domino `{t, s'}` is replaced by `{s, t}`.

## 1. Theorem 1

Let the given moves lead from `N` with the hole at `s` to `N'` with the hole at `s'`. The set `V` consists of `s` and of all places to which the hole comes.

**1.1.** *Let `v ∈ V`, `v ≠ s`. Then `N(v)` is touched by the given moves, and there are cells `s = v_0, v_1, …, v_j = v` in `V` such that `N(v_{i+1})` is a neighbour of `v_i` for all `i < j`.*

*Proof.* A domino that contains a white cell `v` is removed only by a move to `v`, and added only by a move that begins at `v`. So until the hole comes to `v` for the first time, the partner of `v` is `N(v)`. So at this first time the hole comes from a neighbour `u` of `N(v)`, through `N(v)`. The cell `u` is in `V`, and the hole was there earlier. Repeat this with `u` in place of `v`, until `s` is reached. ∎

**1.2 (what has to be changed).** The pairs that are a domino in exactly one of `N` and `N'` form disjoint cycles, and a path from `s` to `s'` if `s ≠ s'`. There are finitely many of them, and they are finite, because cells that are not touched have the same partner in `N` and `N'`. Dominoes of `N` and `N'` alternate on them. All white cells on them are in `V`. We write the white cells of a cycle `C` as `c_0, c_1, …, c_m`, `m ≥ 1`, such that

`N'(c_i) = N(c_{i+1})` for `i < m`, and `N'(c_m) = N(c_0)`;

here we may begin with any white cell of `C`. We write the white cells of the path as `s = p_0, p_1, …, p_l = s'` with `N'(p_i) = N(p_{i+1})` for `i < l`. If `s = s'`, let `l = 0`.

**1.3 (the tour).** During the tour some cells in `V` are *marked*. A cell remains marked for ever. The hole goes only to marked cells.

*Explore(v)* is the following procedure. The hole is at the marked cell `v`. Go through all neighbours `t` of `v`, one after the other. Let `v'` be the present partner of `t`. If `v'` is not in `V` or is marked, do nothing. Otherwise there are two cases.

- (a) `v'` does not lie on one of the cycles. Mark `v'`. Move to `v'`. Explore(`v'`). Move back through `t` to `v`.
- (b) `v'` lies on a cycle `C`. Write its white cells as in 1.2 with `c_0 = v'`. Mark all of them. Move to `c_0`. For `i = 0, …, m − 1` do Explore(`c_i`) and move through `N'(c_i)` to `c_{i+1}`. Do Explore(`c_m`) and move through `N(c_0)` to `v`.

*The tour:* Mark `p_0, …, p_l`. For `i = 0, …, l − 1` do Explore(`p_i`) and move through `N'(p_i)` to `p_{i+1}`. Do Explore(`p_l`).

**1.4.** *The tour is possible. After each Explore(`v`) the hole is at `v`, and the floor is the same as before it, except that the dominoes along the cycles which were met in case (b) have been exchanged.*

*Proof.* As in 1.1, a white cell other than `s` has its partner `N(v)` until the hole comes to it for the first time. In particular this is true for all cells that are not marked, and for the cells `c_{i+1}`, …, `c_m` in (b) and `p_{i+1}`, …, `p_l` in the tour, as long as the hole has not arrived there. So in both cases `t = N(v')`. We use induction on the number of cells in `V` that are not marked.

(a) By the move to `v'` the domino `{t, v'}` is replaced by `{v, t}`. By induction after Explore(`v'`) the hole is at `v'`, and only dominoes along cycles whose cells were not marked before have been exchanged. The marked cell `v` lies on none of them. So `{v, t}` is still a domino. So the hole can move through `t` to `v`, and `{t, v'}` is a domino again.

(b) By the first move `{N(c_0), c_0}` is replaced by `{v, N(c_0)}`. By induction Explore(`c_i`) changes nothing on `C` and nothing at `v`. The cell `N'(c_i) = N(c_{i+1})` is a neighbour of `c_i`, and its partner is `c_{i+1}`, because the hole has not been there. So the hole can move to `c_{i+1}`, and `{c_i, N'(c_i)}` becomes a domino. In the end the hole is at `c_m`. The partner of its neighbour `N'(c_m) = N(c_0)` is `v`. So the hole can move to `v`, and `{c_m, N'(c_m)}` becomes a domino. Now all dominoes along `C` have been exchanged, and `v` is the hole again.

In the same way the hole can move from `p_i` to `p_{i+1}`. The tour ends, because `V` is finite and each Explore begins at a cell that has just been reached for the first time. ∎

**1.5.** *In the end all cells in `V` are marked, and the result is `N'`.*

*Proof.* Suppose that some cell in `V` is not marked in the end. As `s` is marked, by 1.1 there are cells `v, v' ∈ V` such that `N(v')` is a neighbour of `v`, `v` is marked and `v'` is not. For each marked cell Explore has been done. When Explore(`v`) came to the neighbour `t = N(v')`, the partner of `t` was `v'`, and `v'` was not marked. So `v'` was marked then, a contradiction. So all cycles have been met, and by 1.4 the dominoes along all of them and along the path have been exchanged, and nothing else has been changed. ∎

**1.6 (counting).** The hole comes to each cell `v ∈ V`, `v ≠ s`, exactly once *for the first time*, and this happens through `N(v)`. We call this move the entry of `v`. All other moves are returns: at the end of (a) from `v'` through `N(v')`, and at the end of (b) from `c_m` through `N(c_0)`.

*Moves.* So each cell in case (a) causes two moves, a cycle with `m + 1 ≥ 2` white cells causes `m + 2 ≤ 2(m + 1)` moves, and the path causes `l`. Together these are at most `2(|V| − 1)` moves.

*Black cells.* A move through a black cell `t` is the entry of the only cell `v` with `N(v) = t`, or the return that belongs to it. So `t` is touched at most twice. By 1.1 it was touched by the given moves.

*White cells.* During Explore(`v`) each neighbour `t` of `v` causes at most two moves that touch `v`: the hole leaves `v` through `t` and returns through `t`. Apart from that `v` is touched only by its entry and by the move with which the hole leaves `v` after Explore(`v`).

- Let `v ≠ s`. The neighbour `N(v)` causes no moves during Explore(`v`): the hole has just come through it, and so its partner is a cell where the hole was before, and this is marked. So `v` is touched at most `2(deg(v) − 1) + 2 = 2 deg(v)` times.
- Let `v = s`. There is no entry. If `l = 0`, the hole does not leave `s` after Explore(`s`), so `s` is touched at most `2 deg(s)` times. If `l > 0`, the neighbour `N'(s) = N(p_1)` causes no moves during Explore(`s`), because its partner `p_1` is marked. So `s` is touched at most `2(deg(s) − 1) + 1` times. ∎

## 2. Theorem 2

Let `(N_i)`, `i ∈ Z`, be a passage from `M` to `M'`. We call the step from `N_i` to `N_{i+1}` the move `i`. Choose numbers `0 = e_0 < e_1 < e_2 < …` such that for all `k ≥ 0`

*no cell that is touched by a move `i` with `−e_k ≤ i < e_k` is touched by a move `i` with `i < −e_{k+1}` or `i ≥ e_{k+1}`.*

This is possible, because these are finitely many cells, and each is touched only finitely often.

The *ring* `k` consists of two *stages*: the moves `i` with `e_k ≤ i < e_{k+1}`, and those with `−e_{k+1} ≤ i < −e_k`. If a cell is touched in the ring `k` and in the ring `l > k`, then `l = k + 1`: the moves of the ring `k` satisfy `−e_{k+1} ≤ i < e_{k+1}`, and if `l ≥ k + 2`, the moves of the ring `l` satisfy `i < −e_{k+2}` or `i ≥ e_{k+2}`. So every cell is touched in at most two rings, that is, in at most four stages.

Each stage consists of finitely many moves. Replace them by those of Theorem 1, with the same first and last floor. They touch only cells that were touched in this stage before. So each white cell `v` is touched at most `4 · 2 deg(v)` times and each black cell at most `4 · 2` times.

This is a passage from `M` to `M'`: every cell is touched only finitely often, and at the ends of the stages the floors with a hole are the same as in the given passage, so they converge to `M'` for `k → ∞` and to `M` for `k → −∞`. There are infinitely many moves in both directions, because the place of the hole at the ends of the stages leaves every finite set.

For a journey `(N_i)`, `i ≥ 0`, that goes to `M'` take only the stages `e_k ≤ i < e_{k+1}`. Then every cell is touched in at most two stages. ∎

*The corollary.* In `Z^d` every cell has `2d` neighbours, and by Theorem 1 of op-one-free-square-makes-every-domino-floor there is a passage between any two floors. In a strip every cell has at most 4 neighbours, and the passages exist by Theorem 2 of op-domino-floors-of-a-strip-carry-one-number. If the hole of a passage is black, white and black are exchanged, and the bound 32 is still true for all cells. ∎

## 3. Theorem 3

Let `D ≥ 3`. Take a double ray with the cells `…, x_{−1}, x_0, x_1, …`, where `x_i` is white if `i` is even. For `j = 1, …, D − 2` take a square with the white cells `a_j`, `b_j` and the black cells `t_j`, `u_j`, in which both white cells are neighbours of both black ones. Join `v = x_0` to `t_1, …, t_{D−2}`. In this board `v` has `D` neighbours, each `t_j` has 3, and all other cells have 2.

Let `M` consist of the dominoes `{x_{2i−1}, x_{2i}}`, `{t_j, a_j}`, `{u_j, b_j}`, and `M'` of `{x_{2i}, x_{2i+1}}`, `{t_j, b_j}`, `{u_j, a_j}`.

*There is a passage.* In `M` the partner `x_{2i−1}` of `x_{2i}` is a neighbour of `x_{2i−2}`. So a white hole at `x_{2i−2}` can move to `x_{2i}`, and then `{x_{2i−2}, x_{2i−1}}` is a domino, as in `M'`. So the hole can come from the left along `…, x_{−4}, x_{−2}, x_0`, go on to the right along `x_2, x_4, …`, and leave the dominoes of `M'` on the double ray behind. When it is at `v = x_0`, it goes for each `j` through `t_j` to `a_j`, through `u_j` to `b_j`, and through `t_j` back to `v`. Then `{u_j, a_j}` and `{t_j, b_j}` are dominoes.

*Every passage touches `v` often.* Let `Q_j` be the square with the number `j`. It has two white and two black cells, and `{v, t_j}` is the only edge that leaves it. First let the hole be black. If `{v, t_j}` is a domino at some time, the two white cells in `Q_j` have only the partner `u_j` left, a contradiction. So both white cells in `Q_j` are always covered inside `Q_j`, and the hole is never in `Q_j`. So nothing in `Q_j` is changed, and the passage does not lead to `M'`. So the hole is white. It comes from infinity and goes to infinity. The dominoes in `Q_j` have to be changed. A move that touches `Q_j` and does not begin in `Q_j` begins at `v`, goes through `t_j`, and ends in `Q_j`. The hole does not remain in `Q_j`. It can leave `Q_j` only through `t_j`, by a move that ends at `v`. So for each `j` the cell `v` is touched by at least one move that leads into `Q_j` and by one that leads out of `Q_j`. There is also a move with which the hole comes to `v` for the first time, and one with which it leaves `v` for the last time, and these do not lead into or out of the squares. Altogether `v` is touched at least `2(D − 2) + 2 = 2D − 2` times. ∎
