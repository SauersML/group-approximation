---
rg: 2
id: op-one-free-square-makes-every-domino-floor-proof
kind: route
title: Glue with Hall's theorem, and never enter a ball that is finished
target: op-one-free-square-makes-every-domino-floor
requires: []
---

We use the words of the claim. For a set `S` of cells let `∂S` be the set of all neighbours of cells in `S`. Distances are the usual path distances in `Z^d`, and `|x|` is the largest absolute value of a coordinate of `x`. For a floor `N` a set of cells is *`N`-closed* if it is a union of dominoes of `N`. By the symmetric difference `N Δ N'` of two floors we mean the set of all pairs that are a domino in exactly one of them. Its components are cycles and double rays, in which the dominoes of `N` and `N'` alternate.

In the arrow `s → s'` of a floor `N` the hole passes through the black cell `t = N(s')`. An *`N`-path* is a sequence of different white cells with arrows from each to the next. The black cells on it are the partners of its white cells, without the partner of the first one. If a floor with a hole comes from `N` by a start, the hole is at the first cell of an `N`-path, and no other cell of the path has been changed, then the hole can move along it.

## 1. Two facts on neighbours

**1.1.** *If `S` is a finite, not empty set of cells of one colour, then `|∂S| ≥ |S| + |S|^{(d−1)/d}`.*

*Proof.* Take a line in the `i`-th coordinate direction that contains `k ≥ 1` cells of `S`. On this line there are at least `k + 1` neighbours of these cells. Different lines have different cells. So `|∂S| ≥ |S| + p_i`, where `p_i` is the number of these lines, that is, the size of the projection of `S` along the `i`-th direction. By the inequality of Loomis and Whitney `|S|^{d−1} ≤ p_1 ⋯ p_d`, so some `p_i` is at least `|S|^{(d−1)/d}`. ∎

**1.2 (a way in from infinity).** *Let `N` be a floor, `F` a finite `N`-closed set, and `c` a white cell with distance more than `2|F|²` from `F`; if `F` is empty, let `c` be any white cell. Then there are different white cells `c = c_0, c_1, c_2, …` outside `F` with arrows `… → c_2 → c_1 → c_0`, and the hole on this way never touches `F`.*

*Proof.* Let `Q` be the set of all white cells from which one can get to `c` along arrows between white cells outside `F`. Let `B` be the set of the partners of the cells in `Q`. If `s ∉ F` is a white neighbour of `N(s')` with `s' ∈ Q`, then `s = s'` or `s → s'`, so `s ∈ Q`. So `∂B ⊆ Q ∪ F`. Suppose that `Q` is finite. As `|B| = |Q|`, 1.1 gives `|Q| + |F| ≥ |Q| + |Q|^{(d−1)/d}`, so `|Q| ≤ |F|^{d/(d−1)} ≤ |F|²`. And `∂B ⊆ Q` is impossible, so `F` is not empty, and some `s' ∈ Q` has a partner with a neighbour in `F`. So `s'` has distance at most 2 from `F`. From `s'` one gets to `c` by at most `|Q| − 1` arrows, and each arrow joins cells of distance 2. So `c` has distance at most `2|Q| ≤ 2|F|²` from `F`, a contradiction. So `Q` is infinite. Only finitely many arrows end at a given cell. By König's lemma, applied to a tree of shortest ways to `c`, there is an infinite way as stated. Its white cells are not in `F`, and as `F` is `N`-closed, their partners are not in `F` either. ∎

With `F` empty this shows that in every floor there is a ray to every white cell, so there are starts.

## 2. Gluing

**2.1.** *Let `T` be a periodic liquid floor, `M` any floor, and `F` a finite `M`-closed set. Then there is a floor that is equal to `M` on `F` and equal to `T` outside a finite set.*

*Proof.* We may assume that `K` is even, so that the translations by `(KZ)^d` keep the colours.

*Weights.* Let `{s, t}` be a pair of neighbours that is not in `T`, with `s` white. Then `s → T(t)` is an arrow, and there is a `T`-path back from `T(t)` to `s`. Together they give a finite cycle in which every second pair is a domino of `T`, and which contains `{s, t}`. There are only finitely many pairs up to translations in `(KZ)^d`. So we can choose these cycles such that all of them have diameter at most `ℓ`, for some `ℓ`, and that they are translates of finitely many cycles. The translates can be divided into finitely many classes `1, …, m`, such that two different cycles in one class have no cell in common.

Let `F ⊆ {|x| ≤ r}`, let `L > r`, and let `Λ` be the union of all dominoes of `T` that meet `{|x| ≤ L + ℓ}`. Let `T_0` be `T` on `Λ`, and for `j = 1, …, m` let `T_j` be the covering of `Λ` that one gets from `T` by exchanging the dominoes along all cycles of class `j` that lie in `Λ`. For neighbours `x, y ∈ Λ` let `v(x, y)` be the number of those `j ∈ {0, …, m}` for which `{x, y}` is a domino of `T_j`, divided by `m + 1`. Then for each `x ∈ Λ` the sum of `v(x, y)` over `y` is 1, and `v(x, y) ≥ 1/(m+1)` for all neighbours in `{|x| ≤ L}`.

*Hall's condition.* The set `Λ ∖ F` is finite and has as many white as black cells. We show: if `L ≥ r + (m+1)|F|`, then for every set `S` of white cells in `Λ ∖ F`

`|∂S ∩ (Λ ∖ F)| ≥ |S|`.   (∗)

By Hall's theorem `Λ ∖ F` can then be covered with dominoes. Together with `M` on `F` and `T` outside `Λ` this is the floor that we want.

For `r < k ≤ L` let `R_k = {|x| = k}`. As `d ≥ 2`, `R_k` is connected.

*First case: for each `k` there are neighbours `b, w` in `R_k` with `b ∈ ∂S`, `w` white and `w ∉ S`.* Sum `v` over all pairs with one cell in `∂S ∩ Λ`. The sum is `|∂S ∩ Λ|`. The pairs with the other cell in `S` contribute `|S|`. The pairs `{b, w}` just found contribute at least `(L − r)/(m+1)`. So `|∂S ∩ Λ| ≥ |S| + |F|`, and (∗) follows.

*Second case: for some `k` there are no such neighbours.* Then for neighbours in `R_k` either both are in `S ∪ ∂S` or none. As `R_k` is connected, it is contained in `S ∪ ∂S` or disjoint from it.

If `R_k` is disjoint from `S ∪ ∂S`, let `S_1` be the part of `S` in `{|x| < k}` and `S_2` the part in `{|x| > k}`. The partners `M(x)`, `x ∈ S_1`, are in `∂S`, so not in `R_k`, so in `{|x| < k}`. They are not in `F`, because `F` is `M`-closed. The partners `T(x)`, `x ∈ S_2`, are in `{|x| > k}` and in `Λ`. So all these `|S_1| + |S_2|` partners are different elements of `∂S ∩ (Λ ∖ F)`.

If `R_k ⊆ S ∪ ∂S`, let `B` be the set of all black cells in `Λ ∖ F` that are not in `∂S`. No neighbour of a cell in `B` is in `S`, and all white cells in `R_k` are in `S`. Let `B_1` and `B_2` be the parts of `B` in `{|x| < k}` and `{|x| > k}`. As before the partners `M(b)`, `b ∈ B_1`, and `T(b)`, `b ∈ B_2`, are different white cells in `Λ ∖ F`, and they are not in `S`. So `Λ ∖ F` has at least `|S| + |B|` white cells, and it has `|∂S ∩ (Λ ∖ F)| + |B|` black cells. These numbers are equal, and (∗) follows. ∎

## 3. Theorem 2, part 1

Let `T` be a periodic liquid floor. (It is called `M` in the statement.) Let `w_0, w_1, …` be a ray for a start from `T`, and `M'` any floor.

*Notation.* Let `N` be a floor that is equal to `T` at all cells `w_i` with `i ≥ k`. Let `N[k]` be the floor with a hole that one gets from `N` by replacing `{w_i, N(w_i)}` by `{w_{i+1}, N(w_i)}` for all `i ≥ k`. The hole is at `w_k`. From `N[k]` the hole can move to `w_{k+1}`, with the result `N[k+1]`, and back. We call this moving *along the ray*. We are at `T[0]`.

*The plan.* We choose finite sets `∅ = F_{−1} = F_0 ⊆ Λ_0 ⊆ F_1 ⊆ Λ_1 ⊆ F_2 ⊆ …` with union `Z^d` and floors `N_0 = T, N_1, N_2, …` such that for `n ≥ 1`

- `F_n` is `M'`-closed, contains `Λ_{n−1}`, and contains all cells with distance at most `2|F_{n−1}|²` from `F_{n−1}`;
- `N_n` is equal to `M'` on `F_n` and equal to `T` outside `Λ_n`, and `Λ_n` is finite and `T`-closed; `Λ_0 = ∅`.

This is possible by 2.1. Let `k_n` be the smallest number such that `w_i ∉ Λ_n` for all `i ≥ k_n`. So `k_0 = 0`. In stage `n = 0, 1, 2, …` we go from `N_n[k_n]` to `N_{n+1}[k_{n+1}]` by finitely many moves that do not touch `F_{n−1}`. Then every cell is touched only finitely often, and the floors with a hole converge to `M'`: at the end of stage `n` the cells in `F_n` are covered as in `M'`, and from stage `n + 1` on they are not touched any more. (There are infinitely many moves, because `k_n` grows without bound.)

*Stage `n`.* First the hole moves along the ray from `w_{k_n}` to `w_{k_{n+1}}`. This does not touch `Λ_n`, so not `F_n`. We write `k` for `k_{n+1}` and are at `N_n[k]`. The set `N_n Δ N_{n+1}` lies in `Λ_{n+1}` and is a finite union of disjoint cycles. They are disjoint from `F_n`, because `N_n` and `N_{n+1}` are both equal to `M'` there. We exchange the dominoes along these cycles one after the other. Let `N` be the present floor, that is, we are at `N[k]`, and let `C` be the next cycle. `N` is equal to `M'` on `F_n` and to `T` outside `Λ_{n+1}`. We show that by moves that do not touch `F_{n−1}` one can get from `N[k]` to `(N Δ C)[k]`.

*A path to `C`.* Let `c_0` be a white cell in `C`. It is not in `F_n`, so 1.2 applies to `N`, `F_{n−1}` and `c_0`: there is a way `… → c_2 → c_1 → c_0` in `N` that does not touch `F_{n−1}`. As `T` is periodic and liquid, there is a number `κ` such that for any two white cells `x, y` of distance 2 there is a `T`-path from `x` to `y` that stays within distance `κ` of `x`. Outside a large ball the board is connected. So if `i` and `j` are large enough, one can get from `w_i` to `c_j` along arrows of `T`, without touching `Λ_{n+1}`. These are also arrows of `N`. Altogether there is a way from `w_i` to `c_0` along arrows of `N` that does not touch `F_{n−1}`. We follow it only from its last cell on the ray `{w_i : i ≥ k}`, say `w_q`, to the first cell after it that lies in `C`, and leave out loops. (`C ⊆ Λ_{n+1}` contains no cell of the ray.) So we have an `N`-path `P` from `w_q` to a cell `c ∈ C`, with `q ≥ k`, that has no other white cell in common with the ray or with `C`, and does not touch `F_{n−1}`.

*The moves.* The hole moves along the ray from `w_k` to `w_q`. The black cells of the ray that are still changed are partners of cells `w_i`, `i ≥ q`. So `P` is not changed apart from its first cell, and the hole can move along `P` to `c`. Let `s` be the last cell of `P` before `c`. Then `N(c)` is now covered together with `s`. Let `c → c^1 → c^2 → … → c^p → c` be the arrows of `N` around `C` (there is one such direction: from each white cell `x` of `C` go to the neighbour on `C` that is not `N(x)`, and then to its partner). The hole moves to `c^1, …, c^p`. In the next step it passes through `N(c)`, whose domino is `{N(c), s}`. So the hole arrives at `s`, and `{c^p, N(c)}` is a domino. Now all dominoes along `C` are exchanged, and the rest is as it was when the hole was at `s` on its way along `P`. The hole goes back along `P` to `w_q` and along the ray to `w_k`. We are at `(N Δ C)[k]`. The cells that were touched are on the ray, on `P` or on `C`, so not in `F_{n−1}`.

After the last cycle we are at `N_{n+1}[k_{n+1}]`. This proves part 1. ∎

## 4. Theorem 1

*There is a periodic liquid floor.* Let `T` consist of the dominoes `{x, x + e_1}` for all `x` with even first coordinate. Write such a domino as a point `(a, y)` with `a ∈ Z`, `x = (2a, y)`, `y ∈ Z^{d−1}`. Every domino contains exactly one white cell, so the arrows of `T` are arrows between the points `(a, y)`. From `(a, y)` there are arrows to `(a, y ± e)` for every unit vector `e`: a neighbour of the white cell in such a direction is a black cell in the domino `(a, y ± e)`. And there is an arrow to `(a − 1, y)` if the sum of the coordinates of `y` is even, because then the left cell is white, and to `(a + 1, y)` if it is odd. So the rows are one-way streets with alternating directions, and all cross streets can be used in both directions. So one can get from every point to every other.

*Passages.* Let `M` and `M'` be floors. Choose a start from `T`. By part 1 of Theorem 2 there is a journey from this start to `M`, and one to `M'`. The inverse of a move is a move: if the domino `{t, s'}` was replaced by `{s, t}`, the hole is at `s'`, `t` is its neighbour, and the domino `{t, s}` can be replaced by `{s', t}`. So the first journey can be run backwards. It comes from `M` and ends at the start. Continue with the second journey. In this sequence each cell is touched only finitely often. So it is a passage from `M` to `M'`. ∎

## 5. Theorem 2, part 2

Let `M` be a floor that is not liquid, periodic or not. Then for some white cell `a` the set `Q` of all white cells that one can reach from `a` along arrows is not the set of all white cells. Let `Q'` be the set of the partners of the cells in `Q`, and `A = Q ∪ Q'`. If `s ∈ Q` and `t` is a neighbour of `s`, then `M(t) = s` or `s → M(t)`, so `M(t) ∈ Q` and `t ∈ Q'`. So

`∂Q ⊆ Q'`.   (∗∗)

By (∗∗) every pair of neighbours with exactly one cell in `A` has its black cell in `A` and its white cell outside. Let the *wall* be the set of all these pairs. It contains no domino of `M`, because `A` is `M`-closed.

*The wall is infinite.* `Q` is infinite by (∗∗) and 1.1. Let `Z` be the set of the white cells that are not in `Q`. It is not empty. A white neighbour of `M(z)`, `z ∈ Z`, is not in `Q` by (∗∗). So `∂{M(z) : z ∈ Z} ⊆ Z`, and by 1.1 `Z` is infinite. So `A` and its complement are infinite. If the wall were finite, there would be a ball such that no pair in the wall has a cell outside the ball. The complement of the ball is connected, so it would be contained in `A` or in the complement of `A`, a contradiction.

*At most one domino in the wall.* For a floor with a hole at `s` let `z` be the number of its dominoes in the wall, and `z' = z + 1` if `s ∉ Q`, `z' = z` if `s ∈ Q`. A move from `s` through `t` to `s'` replaces `{t, s'}` by `{s, t}`. If `t ∈ A`, a pair `{t, x}` is in the wall if and only if `x ∉ Q`. So `z` changes by 1 if `s ∉ Q`, and by −1 if `s' ∉ Q`, and `z'` does not change. If `t ∉ A`, no pair with `t` is in the wall, and `s, s' ∉ Q` by (∗∗). So again `z'` does not change. For a start from `M` with the ray `… → w_1 → w_0` the number `z` is the number of `i` with `w_{i+1} ∉ Q` and `M(w_i) ∈ A`, that is, `w_i ∈ Q`. As no arrow leaves `Q`, there is at most one such `i`, and none if `w_0 ∉ Q`. So `z' ≤ 1` at the start. So `z ≤ z' ≤ 1` for ever, and a floor that is the limit has at most one domino in the wall.

*There are floors with two dominoes in the wall.* Let `T` be the floor from section 4. By the argument on cycles in 2.1 each pair of neighbours is a domino of `T` or lies on a cycle of bounded diameter in which every second pair is a domino of `T`. The wall is infinite, so it contains two pairs that are so far apart that these cycles are disjoint and that neither pair meets the cycle of the other. If we exchange the dominoes along these cycles where necessary, we get a floor that contains both pairs. It cannot be reached from any start from `M`. ∎

*The direction of time.* Let `L` be a periodic liquid floor. Suppose that it has at most one domino in the wall. By the argument on cycles in 2.1, for `L` in place of `T`, there is a number `ℓ` such that every pair of neighbours that is not a domino of `L` lies on a cycle of diameter at most `ℓ` that is formed by arrows of `L`. Take a pair `{x, b}` in the wall, with `x` white and `b` black, that is far away from the only domino of `L` in the wall. Then `L(b) ∈ Q`: otherwise `{b, L(b)}` would be a domino of `L` in the wall, next to the pair. So the arrow `x → L(b)` of its cycle leads into `Q`, and another arrow `s → s'` of the cycle leads out of `Q`. By (∗∗) it passes through a black cell `t ∈ A`, and `{t, s'}` is a domino of `L` in the wall, at distance at most `ℓ` from the pair. This is a contradiction. So `L` has at least two dominoes in the wall, and it cannot be reached from a start from `M`. ∎
