---
rg: 2
id: op-frozen-domino-floors-keep-all-but-one-line-proof
kind: route
title: A height that grows as fast as it can, and a ray that changes only at its tip
target: op-frozen-domino-floors-keep-all-but-one-line
requires: [op-one-free-square-makes-every-domino-floor]
---

From op-one-free-square-makes-every-domino-floor we use only the definitions. The partner of `x` in a floor `M` is `M(x)`.

## Theorem 1

**(1) ⇒ (2).** If one can get from every white cell to every other along arrows, there are round trips.

**(2) ⇒ (3).** This holds for every floor `M` of `Z²`, periodic or not. Draw the graph `Z²` in the plane, with the cells as points and edges of length 1 between neighbours; it divides the plane into unit squares. An *alternating cycle* is a simple closed curve along edges in which every second edge is a domino of `M`. A shortest round trip along arrows gives such a cycle: the arrow `s → s'` becomes the way `s, M(s'), s'`. Conversely, an alternating cycle gives a round trip for a white hole in one of its two directions, and in the other one a round trip for a black hole.

Let `C` be an alternating cycle that surrounds the smallest number of unit squares. If this number is 1, the two dominoes of `M` on `C` form a 2×2 square of cells. Suppose that it is at least 2, and let `D` be the closed disc bounded by `C`.

There is an edge in `D` that is not on `C` but starts at a point `x` of `C`: take a unit square in `D` that has an edge on `C`. Its boundary is not `C`. Go around it from this edge until the first edge that is not on `C`. Let `x` be white; if it is black, exchange the colours in what follows. Let `{x, y}` be the edge. It is not a domino, because the domino at `x` is on `C`. Let `x_1 = M(y)`. If `y` is on `C`, then `x_1` is on `C`. If `y` is inside, then `x_1` is inside, because the points on `C` are partners of each other. As long as `x_i` is inside, choose a neighbour `y_i ≠ M(x_i)` of `x_i`. It lies in `D`. Let `x_{i+1} = M(y_i)`. After finitely many steps `x_i` lies on `C`, or `x_i = x_j` for some `j < i`. In the second case the arrows from `x_j` to `x_i` contain a round trip whose cells are all inside. In the first case go from `x_i` on along `C` in the direction of the arrows until `x`, if `x_i ≠ x`. This is a round trip that contains the edge `{x, y}`. In both cases we have an alternating cycle in `D` that is different from `C`. So it surrounds fewer unit squares than `C`, a contradiction.

**(3) ⇒ (1).** Let `M` be periodic and not liquid. We show that `M` has the form described in the theorem, and that no two dominoes form a square.

*Height.* Now the cells are unit squares, and we look at their corners. There is a function `h` on the corners of the cells such that along a side of a cell with a black cell on the left it grows by 1 if the side does not cut a domino into two, and changes by −3 if it does. (Around a black cell the changes are three times 1 and once −3; around a white cell they are the opposite. So the sum around each cell is 0.) This is the height function of Thurston.

*(a) `|h(p + v) − h(p)| ≤ 2` for `v = (±1, ±1)`.* There are two ways of two steps from `p` to `p + v`, on both sides of one cell. On one of them both steps have a black cell on the left, on the other both have a white one. On the first the height changes by at most 2, on the second by at least −2.

So `|h(p) − h(q)| ≤ 2m + 3`, if `m` is the larger of the two coordinates of `p − q` in absolute value: after at most one step of length 1 the rest can be done by at most `m` diagonal steps.

*(b) The mean slope.* Let `M` be invariant under `(KZ)²`, with `K` even. For `λ ∈ (KZ)²` the difference `h(p + λ) − h(p)` does not depend on `p`, and it is additive in `λ`. So there are real numbers `α, β` with `h(p + λ) − h(p) = αλ_1 + βλ_2`, and a number `c` such that `|h(p) − h(q) − α(p_1 − q_1) − β(p_2 − q_2)| ≤ c` for all `p, q`. From (a) for far points in the directions `(±1, ±1)` we get `|α| + |β| ≤ 2`.

*(c) A wall.* As `M` is not liquid, for some white cell `a` the set `Q` of all white cells that one can reach from `a` is not the set of all white cells. Let `A` be the union of `Q` and all partners of cells in `Q`. If `s ∈ Q` and `t` is a neighbour of `s`, then `M(t) = s` or `s → M(t)`, so `t ∈ A`. So every side between a cell in `A` and a cell outside `A` has its black cell in `A`, and it cuts no domino. There are such sides. Direct them such that `A` is on the left. At each corner as many of these sides end as begin. So starting with one of them we can go on from side to side for ever. On this way the height grows by 1 with each step. So no corner is visited twice. Let `p_0, p_1, …` be the corners on this way. Two steps in the same direction one after the other are impossible, because then two neighbouring cells would lie on the left, and both would be black. So horizontal and vertical steps alternate, and both coordinates of `p_n − p_0` have absolute value at most `(n + 1)/2`. With (b) we get

`n = h(p_n) − h(p_0) ≤ (|α| + |β|)(n + 1)/2 + c`

for all `n`. So `|α| + |β| ≥ 2`, and with (b) `|α| + |β| = 2`.

*(d) The form of `M`.* A rotation by 90° around the centre of a cell keeps the colours. So we may assume that `α, β ≥ 0`. Then `h(p + (K, K)) − h(p) = (α + β)K = 2K` for all `p`. By (a) each of the `K` diagonal steps contributes at most 2. So `h(p + (1, 1)) − h(p) = 2` for all `p`. So on the way from `p` to `p + (1, 1)` that has black cells on its left no side cuts a domino. Let `z` be the cell with the corners `p` and `p + (1, 1)`. If `z` is black, this is the way to the right and then up, along the lower and the right side of `z`. If `z` is white, it is the way up and then to the right, along the left and the upper side of `z`. So every black cell is covered together with its left or its upper neighbour, and every white cell together with its right or its lower neighbour.

Now suppose that two dominoes form a square. Its two white cells lie on a diagonal. So if the dominoes are horizontal, one of the white cells is covered with its left neighbour, and if they are vertical, one of them is covered with its upper neighbour. Both are impossible. This proves (3) ⇒ (1).

*The diagonals.* So let `M` be frozen, and turned as in (d); by what was shown, a frozen periodic floor is not liquid. Write `x → right` if the white cell `x` is covered with `x + (1, 0)`, and `x → down` if with `x + (0, −1)`. The black cell `x + (1, 0)` is covered with its left neighbour `x` or with its upper neighbour `x + (1, 1)`. So exactly one of the following is true: `x → right`, or `x + (1, 1) → down`. So `x` and `x + (1, 1)` have the same choice. And if a choice for every diagonal of white cells is given, each black cell `x + (1, 0)` is covered exactly once, so that we have a floor. It has no two dominoes that form a square, by the argument above. By (2) ⇒ (3), which holds for all floors, it is frozen. ∎

## Theorem 2

Let `M` be frozen. For a ray `ρ = (… → u_2 → u_1 → u_0)` of different white vertices let `M_ρ` be the floor with a hole at `u_0` in which `{u_i, M(u_i)}` is replaced by `{u_{i+1}, M(u_i)}` for all `i ≥ 0`.

*A move changes the ray only at its tip.* Let the hole of `M_ρ` move from `u_0` through `t` to `s'`. If `t = M(u_i)` for some `i`, then `i = 0`: otherwise `u_0 → u_i` is an arrow of `M`, and `u_0 → u_i → u_{i−1} → … → u_0` is a round trip. For `i = 0` we have `s' = u_1`, and the result is the floor with a hole for the ray `… → u_2 → u_1`. If `t` is not one of the `M(u_i)`, then its domino is the one of `M`, so `s' = M(t)`, and `u_0 → s'` is an arrow of `M`. As `t ≠ M(u_i)`, `s'` is not one of the `u_i`. The result is the floor with a hole for the longer ray `… → u_1 → u_0 → s'`.

So at every time we have a ray, and with each move it becomes one arrow longer or shorter at its tip. Let `H_i` be the length after `i` moves, counted such that `H_0 = 0`; it can be negative. At the beginning the ray is `… → w_1 → w_0`.

*First case: `H_i` is not bounded from below.* For each `j` there are infinitely many times at which `H_i ≤ −j`. At the first time at which a new smallest value `−j` is reached, the ray is `… → w_{j+1} → w_j`. At this time the floor is equal to `M` at all vertices that are not among the `w_i`, `M(w_i)` with `i ≥ j`. For each vertex this holds for infinitely many times. So the limit is `M`.

*Second case: `H_i` is bounded from below.* Suppose that some value `H` is taken infinitely often, and let `H` be the smallest such value. After some time all `H_i` are at least `H`. From then on the part of the ray up to length `H` does not change any more. So the hole is at the same vertex infinitely often. This is not allowed in a journey. So `H_i` goes to infinity. For each `H` the part of the ray up to length `H` is constant after some time. All these parts together form a double sequence of different vertices with arrows, `… → w_{j+1} → w_j → v_1 → v_2 → …` for some `j ≥ 0`. In the limit the dominoes along this double ray are exchanged and no others. (At the last time at which the length is `H`, the ray is the part of the double ray up to length `H`, and outside of it the floor is `M`.) So the limit differs from `M` by exactly one line, and the line contains all `w_i` with `i ≥ j`.

*All these floors can be reached.* `M` is reached if the hole goes back along `w_0, w_1, w_2, …` for ever. Let `M'` differ from `M` by a line as in the statement. The dominoes of `M` and the other edges alternate on the line. So its white vertices, in one of the two directions, form a double sequence with arrows of `M`, and as the line contains the edges of the arrows `w_{i+1} → w_i` for `i ≥ j`, this sequence is `… → w_{j+1} → w_j → v_1 → v_2 → …`. The hole goes back from `w_0` to `w_j` and then on to `v_1, v_2, …` for ever. Each vertex is touched only finitely often, and the limit is `M'`. ∎

## Theorem 3

Let `G` be a tree. If `M` and `M'` differ by exactly one line, its white vertices in one of the two directions form a double sequence `(u_i)` with arrows `u_i → u_{i+1}` of `M`. A hole that comes from infinity and goes through all `u_i` in this order makes `M'` from `M`.

Now let `(N_i)`, `i ∈ Z`, be a passage from `M` to `M' ≠ M`, and let the hole be white; for a black hole exchange the colours. In a move from `s` through `t` to `s'` let the hole walk along the edges `{s, t}` and `{t, s'}`. Then an edge becomes a domino when the hole walks along it from its white end to its black end, and it stops being a domino when the hole walks along it in the other direction. Nothing else changes.

If we remove an edge `e` from the tree, two parts are left. As the vertices of `e` are touched only finitely often, the hole walks along `e` only finitely often. So for all early times it is in one of the two parts, and for all late times it is in one of them. If these two parts are different, the hole has crossed `e` once more in one direction than in the other, so `e` belongs to exactly one of `M` and `M'`. If they are equal, it has crossed `e` equally often in both directions, and `e` belongs to both or to none.

As `M ≠ M'`, there is an edge `e` that belongs to exactly one of them. The hole goes to infinity for early and for late times, because each vertex is touched only finitely often. And for each edge it stays on one side of it. As every vertex has only finitely many neighbours, the hole comes from one end `ε` of the tree and goes to one end `ε'`. By what was shown for `e`, they are different. The edges that separate `ε` from `ε'` are exactly the edges of the double ray from `ε` to `ε'`. So these are exactly the edges that belong to one of `M`, `M'` and not to the other. As both are perfect matchings, their dominoes alternate on it. So `M` and `M'` differ by exactly one line. ∎
