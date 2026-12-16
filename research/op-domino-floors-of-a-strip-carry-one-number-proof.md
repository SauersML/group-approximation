---
rg: 2
id: op-domino-floors-of-a-strip-carry-one-number-proof
kind: route
title: A hole in a strip can get everywhere, so one can work in a window that moves along
target: op-domino-floors-of-a-strip-carry-one-number
requires: [op-one-free-square-makes-every-domino-floor, op-frozen-domino-floors-keep-all-but-one-line]
---

The board is the strip `Z × {1, …, k}`. We draw the cell `(x, y)` as the unit square with the corners `(x − 1, y − 1)` and `(x, y)`. So the *line* `x` separates the columns `x` and `x + 1`. The *rim* consists of the lower sides of the cells `(x, 1)` and the upper sides of the cells `(x, k)`. For a floor `N`, with or without a hole, `N(z)` is the partner of the cell `z`. Arrows and `N`-paths are defined as in op-one-free-square-makes-every-domino-floor: `s → s'` if `s'` is white, `s' ≠ s`, and `N(s')` is a neighbour of the white cell `s`.

## 1. The number

For any floor, with or without a hole, let `f_x` be the number of dominoes that are cut by the line `x` and have their white cell on the left, minus the number of those that have it on the right. Let `w_x` and `b_x` be the numbers of white and black cells in the column `x`. For even `x` we have `w_x = ⌊k/2⌋`, `b_x = ⌈k/2⌉`, for odd `x` it is the other way round. Clearly

`−b_x ≤ f_x ≤ w_x`.   (1)

If all cells in the column `x` are covered, then

`f_x − f_{x−1} = w_x − b_x`.   (2)

For the dominoes inside the column cover equally many white and black cells. The other white cells in the column are covered across the line `x`, with the white cell on the left, or across the line `x − 1`, with the white cell on the right; for the other black cells it is the opposite.

**Theorem 1.** Let `M` be a floor. By (2) `f_x` is the same for all even `x`, and `n(M) = f_x + ⌈k/2⌉` for even `x`. By (1) `0 ≤ n(M) ≤ k`. For odd `x` we get `f_x = n(M) − ⌊k/2⌋`. So for all `x`

`f_x = n(M) − b_x`.   (3)

Let `p` be the number of white cells in the column `x` that are covered with their right neighbour, and `r` the number of such black cells. Then `f_x = p − r`, so `n(M) = p + (b_x − r)`, as claimed.

If `n(M) = k`, then `f_x = w_x` for all `x`, so every white cell is covered with its right neighbour. If `n(M) = 0`, then `f_x = −b_x` for all `x`, so every black cell is covered with its right neighbour and every white cell with its left one. Both are floors.

*Row floors.* Let `Y` be a set of rows. Cover each white cell in the rows of `Y` with its right neighbour and each white cell in the other rows with its left neighbour. This is a floor. On an even line `x` a row `y` is cut with the white cell on the left if `y` is even and `y ∈ Y`, with the white cell on the right if `y` is odd and `y ∉ Y`, and not at all otherwise. So the number of this floor is `|Y|`. So all values from 0 to `k` occur. ∎

*With a hole.* Let `N` be a floor with a white hole in the column `x_0`. In this column `w_x − 1` white cells are covered. So (2) holds for all other columns, and for `x_0` the right side is smaller by 1. So there is a number `n` such that (3) holds with `n + 1` for all lines to the left of the hole (`x < x_0`), and with `n` for all lines `x ≥ x_0`. We call `n + 1` the *left number* and `n` the *right number* of `N`. By (1) `0 ≤ n` and `n + 1 ≤ k`.

*Heights.* A height function `h` of a floor is a function on the corners that changes by `+1` along each side with a black cell on the left if this side cuts no domino, and by `−3` if it does. (For sides on the rim take the chessboard colouring of the whole plane. They cut no domino.) The sum of the changes around a black cell against the clock is `3 − 3 = 0`, and in the same way it is 0 around a white one. So every floor has a height function, unique up to a constant. Along the lower rim the height changes by `+1` if one goes from `(x − 1, 0)` to `(x, 0)` with `x` even, and by `−1` if `x` is odd. So we can choose the constant such that `h(x, 0)` is 1 for even `x` and 0 for odd `x`. If one goes up along the line `x`, the height changes at each cell of the column `x` by `+1` or `−3` if it is black, by `−1` or `+3` if it is white. So by (3)

`h(x, k) − h(x, 0) = b_x − w_x + 4f_x = 4n(M) − 3b_x − w_x = 4n(M) − k − 2b_x`.

As `2b_x` is `k + 1`, `k` or `k − 1`, this gives `h(x, k) ∈ {4n(M) − 2k, 4n(M) − 2k + 1}` for all `x`: for even `k` we have `2b_x = k` and `h(x, 0) ∈ {0, 1}`; for odd `k` we have `2b_x = k + 1` and `h(x, 0) = 1` if `x` is even, and `2b_x = k − 1` and `h(x, 0) = 0` if `x` is odd. So

*at the lower rim the heights are 0 and 1, at the upper rim they are `4n − 2k` and `4n − 2k + 1`, with `n = n(M)`.*   (4)

At each corner of the rim the height depends only on the corner and on `n(M)`. All heights have absolute value at most `3k + 1`.

If `N` is a floor with a hole, there is a height function on each part of the strip that does not surround the hole. Around a white hole the sum of the changes against the clock is `−4`. To the left of the hole the heights at the rim satisfy (4) with the left number, to the right of it with the right number, if the constant is chosen in the same way.

## 2. A hole in a strip can get everywhere

**2.1.** *Let `N` be a floor of the strip with a white hole at `s`. Then for every white cell `z ≠ s` there is an `N`-path from `s` to `z`.*

*Proof.* Let `Q` be the set of `s` and of all white cells that one can reach from `s` along arrows, and let `A` be `Q` together with the partners of the cells in `Q` other than `s`. Suppose that `Q` does not contain all white cells.

If `q ∈ Q` and `t` is a neighbour of `q`, then `N(t) = q` or `q → N(t)`. So `t ∈ A`. So a side between a cell in `A` and a cell of the strip outside `A` has its black cell in `A`, and it cuts no domino. We call these sides *walls*. There are walls, because the strip is connected. `A` is connected too: each arrow leads through neighbouring cells of `A`.

Direct each wall such that `A` is on its left. At a corner that is not on the rim as many walls end as begin. At a corner on the rim there is at most one wall, and it is vertical. So each wall lies on a *way* of walls that can be continued in both directions until it reaches the rim, comes back to a corner where it has been, or goes on for ever. Along such a way the height grows by 1 with each step. Two steps in the same direction one after the other are impossible, because the two cells on their left would be neighbours and both black. So horizontal and vertical steps alternate.

As `A` is connected and no wall separates two cells of `A`, all of `A` lies on the left of every closed way without repeated corners, and also on the left of every way from rim to rim.

*No way is closed.* Take a closed way without repeated corners. The sum of the height changes along it is its length. If it runs against the clock, the sum is 0 or `−4`. If it runs with the clock, `A` is outside, so the hole is not inside, and the sum is 0. Both are contradictions. So no way comes back to a corner where it has been.

*No way is infinite.* An infinite way, followed in the direction in which it is infinite, leaves every finite part of the strip. So after some time it is only to the left or only to the right of the hole. There the heights are bounded, but along the way they grow or fall without end, a contradiction.

*No way leads from one line of the rim to the same line.* Such a way has at least 3 steps. Together with a piece of the rim it surrounds a region. Along the rim the height changes altogether by at most 1. If the region is on the left of the way, the sum around it against the clock is 0 or `−4`. If it is on the right, it does not contain the hole, and the sum is 0. So the length of the way is at most 1, a contradiction.

*No way leads from the lower to the upper rim.* It would have at least `k` vertical steps, so at least `2k − 1` steps. `A` would be on the left of it, that is, in the direction of the left end of the strip. So the part of the strip on the right of the way does not contain the hole. In this part there is a height function that satisfies (4) with the right number `n`. (The part contains whole lines far to the right, and along the rim the changes are the same for all floors.) So `2k − 1 ≤ (4n − 2k + 1) − 0`, so `n ≥ k − ½`, so `n ≥ k`. But `n + 1 ≤ k`.

*No way leads from the upper to the lower rim.* It would also have at least `2k − 1` steps, and now the part on its right does not contain the hole and is the part towards the left end. With the left number `n + 1` we get `2k − 1 ≤ 1 − (4(n + 1) − 2k)`, so `n + 1 ≤ ½`, so `n + 1 ≤ 0`. But `n ≥ 0`.

So there is no wall, a contradiction. So `Q` contains all white cells. If one leaves out loops, one gets paths. ∎

*Remark (floors without a hole).* Let `M` be a floor of the strip with `0 < n(M) < k`. Then one can get from every white cell `s` to every other along arrows, so `M` is liquid. The proof is the same, with the partner of `s` added to `A` and with `n(M)` in place of both numbers: a way between the two lines of the rim would give `n(M) ≥ k` or `n(M) ≤ 0`. If `n(M) = k`, every arrow leads to the left, from `(x, y)` to `(x − 2, y)` or `(x − 1, y ± 1)`; if `n(M) = 0`, every arrow leads to the right. So these two floors are frozen.

**2.2.** *Let `N` and `N'` be floors of the strip with a white hole that are equal outside a finite set of cells. Then finitely many moves lead from `N` to `N'`.*

*Proof.* Let the holes be at `s` and `s'`. The pairs that are a domino in exactly one of `N` and `N'` form finitely many disjoint cycles and, if `s ≠ s'`, one path from `s` to `s'`. Dominoes of `N` and `N'` alternate on them. Let `C` be one of the cycles. By 2.1 there is an `N`-path from `s` to a cell of `C`. We follow it to its first white cell `c` on `C`. The hole moves along this path to `c`, then around `C`, and back along the path to `s`. As shown in op-one-free-square-makes-every-domino-floor-proof, Section 3, "The moves", the result is the floor with a hole at `s` in which the dominoes along `C` have been exchanged. (The last step around `C` leads to the cell of the path before `c`. If this is `s`, the way back is already finished.) We do this for all cycles, one after the other. Now only the path from `s` to `s'` is left. It begins at `s` with a domino of `N'`, and so it is an `N`-path from `s` to `s'`. The hole moves along it. ∎

**2.3 (a uniform version).** *For all `k` and `w` there are numbers `R` and `c` with the following property. Let `N` and `N'` be floors of the strip with a white hole that are equal outside of `w` consecutive columns, and let both holes lie in these columns. Then at most `c` moves lead from `N` to `N'`, and they touch only cells whose distance from these columns is at most `R`.*

*Proof.* Suppose that this is false for some `k` and `w`. Then for every `i` there are `N_i`, `N'_i` for which it is false with `R = c = i`. After a translation by an even number of columns the `w` columns begin at 0 or 1, and we may assume that they are the same for all `i`. For each cell there are only finitely many possible partners. So by passing to a subsequence we may assume that the holes of all `N_i` are at the same place, those of all `N'_i` too, and that `N_i` and `N'_i` converge at each cell. The limits `N` and `N'` are floors with a white hole that are equal outside the `w` columns. By 2.2 finitely many moves lead from `N` to `N'`. They touch only finitely many cells. For large `i` the floors `N_i` and `N` are equal at all these cells. So the same moves can be made from `N_i`. They lead to a floor that is equal to `N'`, and so to `N'_i`, at the touched cells and in the `w` columns, if `i` is large, and equal to `N_i`, and so to `N'_i`, at all other cells. For large `i` this contradicts the choice of `N_i`, `N'_i`. ∎

## 3. Gluing

**3.1.** *Let `M` and `E` be floors of the strip with the same number, and `b − a ≥ 6k + 3`. Then there is a floor that is equal to `M` in all columns `x ≤ a` and equal to `E` in all columns `x ≥ b`.*

*Proof.* Let `Γ` be the directed graph whose vertices are the corners and whose edges are the sides, directed such that the black cell is on the left. Around every cell the sides form a directed cycle of length 4. Every side belongs to a cell of the strip. So for an edge `p → q` there is a way of length 3 from `q` to `p`. Let `d(p, q)` be the length of the shortest directed way from `p` to `q`.

Let `h_M` and `h_E` be the height functions that satisfy (4). By (4) they are equal on the rim. For each edge `p → q` of `Γ` they change by `+1` or `−3`. So they are congruent modulo 4 at every corner. Let `K_1` be the set of all corners on the lines `x ≤ a`, `K_2` the set of those on the lines `x ≥ b − 1`, and `K` the union of `K_1`, `K_2` and the rim. Let `H` be `h_M` on `K_1` and on the rim, and `h_E` on `K_2`. For all `p, q ∈ K` we have

`H(q) ≤ H(p) + d(p, q)`.   (5)

This is clear if both values are values of `h_M` or both are values of `h_E`. Otherwise one of `p, q` lies in `K_1` and the other in `K_2`, so `d(p, q) ≥ b − 1 − a ≥ 6k + 2`, and all heights have absolute value at most `3k + 1`.

For every corner `q` let `h(q)` be the minimum of `H(p) + d(p, q)` over all `p ∈ K`. By (5) `h = H` on `K`. If `p → q` is an edge, then `h(q) ≤ h(p) + 1` and `h(p) ≤ h(q) + 3`. And all numbers `H(p) + d(p, q)` are congruent to `h_M(q)` modulo 4. So `h(q) − h(p)` is 1 or `−3`. The sum of these changes around each cell is 0. So on each cell there is exactly one side with the change `−3`. It is not on the rim, because there `h = H`. Join each cell to its neighbour across this side. This is a floor with the height function `h`. All sides of the cells in the columns `x ≤ a` have their corners in `K_1`, so these cells are covered as in `M`; and the cells in the columns `x ≥ b` are covered as in `E`. ∎

**3.2.** *Let `0 ≤ n < k`, let `L` be a floor with the number `n + 1` and `M` a floor with the number `n`. If `b − a ≥ 12k + 11`, there is a floor with a white hole that is equal to `L` in all columns `x ≤ a` and equal to `M` in all columns `x ≥ b`, and whose hole lies between them.*

*Proof.* Let `Y` be a set of `n` rows and `y` a row that is not in `Y`. Let `E^+` be the row floor for `Y ∪ {y}` and `E` the row floor for `Y`. By 3.1 there are a floor that is equal to `L` for `x ≤ a` and to `E^+` for `x ≥ a + 6k + 3`, and a floor that is equal to `E` for `x ≤ b − 6k − 3` and to `M` for `x ≥ b`. Choose a white cell `s` in the row `y` with `a + 6k + 5 ≤ x ≤ b − 6k − 5`. Take the first floor for the dominoes to the left of `s` and the second one for the dominoes to the right of `s`. In detail: in the columns between `a + 6k + 3` and `b − 6k − 3` all dominoes lie in rows. In the rows other than `y` the two floors are equal there. In the row `y` the white cells to the left of `s` are covered with their right neighbours, and those to the right of `s` with their left neighbours. So exactly `s` is not covered. ∎

## 4. One step

**4.1.** *Let `M` and `M'` be floors with `n(M') = n(M) + 1`. Then there is a passage from `M` to `M'` in which a white hole comes from the left end and goes to the right end. No cell is touched more than `c'` times, where `c'` depends only on `k`.*

*Proof.* Let `W = 12k + 12`. For every `t ∈ Z` let `N_t` be a floor with a white hole that is equal to `M'` in the columns `x ≤ tW` and equal to `M` in the columns `x ≥ (t + 1)W`, and whose hole lies between them. `N_t` and `N_{t+1}` are equal outside the columns from `tW + 1` to `(t + 2)W − 1`, and both holes lie in these columns. By 2.3, with `w = 2W − 1`, at most `c` moves lead from `N_t` to `N_{t+1}`, and they touch only cells with distance at most `R` from these columns. Do this for all `t ∈ Z`, one after the other. Each cell is touched only for a bounded number of values of `t`, and at most `c` times for each. For `t → ∞` the floors with a hole converge to `M'`, for `t → −∞` they come from `M`. ∎

Every move can be undone. So there is also a passage from `M'` to `M`, in which the hole comes from the right end and goes to the left end.

## 5. Theorem 2

*What a passage can do.* Let the hole walk along the edges `{s, t}` and `{t, s'}` in a move from `s` through `t` to `s'`. If it is white, an edge becomes a domino when the hole walks along it from white to black, and stops being one when the hole walks along it from black to white. In both cases `f_x` grows by 1 if the hole crosses the line `x` from left to right, and becomes smaller by 1 if it crosses it from right to left. For a black hole it is the opposite. The hole crosses each line only finitely often. So a passage from one end of the strip to the other changes the number of the floor by 1 or by `−1`, and a passage that comes from one end and goes back to the same end does not change it. In the second case let the end be the left one. For each line the hole is on its left side for all early and all late times. So only finitely many cells to the right of the line are touched. So the floors before and after the passage are equal far to the right.

*At least so many.* From this it follows that `|n(M) − n(M')|` passages are necessary. If `n(M) = n(M')` and `M ≠ M'`, at least one passage is necessary. If one passage is enough, it does not change the number, so it comes from one end and goes back to it, and `M` and `M'` are equal far out at the other end.

*So many are enough.* If `n(M) < n(M')`, choose floors `M = M_0, M_1, …, M_p = M'`, `p = n(M') − n(M)`, such that the numbers grow by 1 with each step, and use 4.1. If `n(M) > n(M')`, use the inverse passages.

Let `n(M) = n(M') = n` and `M ≠ M'`. By Theorem 1 `0 < n < k`. Choose a floor `X` with the number `n + 1`. By 4.1 there are a passage from `M` to `X` and one from `X` to `M'`. So two are enough.

Now let `M` and `M'` also be equal far to the right. (If they are equal far to the left, reflect the strip by `(x, y) ↦ (−x, y)`. This keeps the colours.) Consider the passage from `M` to `X` from the proof of 4.1. There `N_t` is equal to `X` for `x ≤ tW` and to `M` for `x ≥ (t + 1)W`. In the same way let `N'_t` be the floors with a hole for the passage from `M'` to `X`. Choose `t` so large that `M` and `M'` are equal for `x ≥ (t + 1)W`. Then `N_t` and `N'_t` are equal outside a finite set. The hole comes from the left end as in the passage from `M` to `X` until `N_t` is reached. By 2.2 finitely many moves lead from `N_t` to `N'_t`. From there the hole goes back to the left end as in the passage from `M'` to `X`, run backwards. The number of moves from `N_t` to `N'_t` and the cells they touch are bounded by 2.3, because `N_t` and `N'_t` are equal outside the columns from `tW + 1` to `(t + 1)W − 1`. The result is `M'`. So one passage is enough, and again no cell is touched more often than a constant that depends only on `k`. ∎

## 6. Theorem 3

*The numbers `μ(e)`.* Let `U` be as in the definition, and let `U' ⊆ U` be another such set for `e`. `U ∖ U'` is finite. Let `φ` be the function on the edges that is `+1` on the dominoes of `M'` and `−1` on those of `M`, added up, and direct all edges from white to black. At each vertex the sum of `φ` is 0, because `M` and `M'` cover it once. So as much of `φ` flows into `U` as into `U'`. Any two such sets contain a third one. So `μ(e)`, which is the total flow of `φ` into `U`, does not depend on `U`. In the same way the sum of all `μ(e)` is 0, because only finitely many vertices lie outside of all the sets `U`.

*What a passage does.* As in Section 5 a white hole that walks along an edge changes the flow `φ` on it by `+1` in the direction in which it walks, and a black hole by `−1`. A hole of a passage leaves every finite set for early and for late times, and it crosses each edge only finitely often. So it comes from one end and goes to one end. For a white hole that comes from `e` and goes to `e' ≠ e` this changes `μ(e)` by `−1` and `μ(e')` by `+1`, for a black hole it is the opposite, and nothing else changes. If `e = e'`, no `μ` changes. At all ends other than `e` and `e'` the floors before and after are equal outside a finite set.

*The bound.* Let `p` passages lead from `M` to `M'`. Together they have `2p` ends at which they come or go, counted with multiplicity. At an end `e` they contribute `±1` each to `μ(e)`. So if `μ(e) ≠ 0`, at least `|μ(e)|` of them are at `e`. If `μ(e) = 0` and `M`, `M'` differ arbitrarily far out towards `e`, at least one of them is at `e`, and as the sum of their contributions is 0, at least two. So `2p ≥ Σ|μ(e)| + 2q`.

*Where it is exact.* For the strip there are two ends, and `|μ(e)| = |n(M) − n(M')|` at both. So if the numbers are different, the bound is `|n(M) − n(M')|`. If they are equal, the bound is `q`, the number of ends at which `M` and `M'` differ arbitrarily far out. This is the number in Theorem 2, except if `q = 0` and `M ≠ M'`, when one passage is needed.

`Z^d` with `d ≥ 2` has one end, and by op-one-free-square-makes-every-domino-floor one passage is always enough. As the sum of all `μ(e)` is 0, `μ` is 0 at the only end. So the bound is 1 if `M` and `M'` differ arbitrarily far out, and otherwise 0.

Let `G` be a tree with finitely many ends. The edges that belong to exactly one of `M` and `M'` form disjoint double rays, because there are no cycles in a tree. Let `r` be their number. By op-frozen-domino-floors-keep-all-but-one-line, Theorem 3, the dominoes along each of them can be exchanged by one passage. So `r` passages are enough. Two disjoint rays in a tree never lead to the same end. So the `2r` ends of the double rays are different, `r` is finite, and at each of these ends `μ` is 1 or `−1`. So the bound is at least `r`. (If `r = 0`, then `M = M'`. So the exception does not occur here.) ∎
