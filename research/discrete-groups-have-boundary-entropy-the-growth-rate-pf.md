---
rg: 2
id: discrete-groups-have-boundary-entropy-the-growth-rate-pf
kind: route
title: "Different orbit points that are not behind each other have boundary points that the group separates; and separated boundary points lie behind different orbit points"
target: discrete-groups-have-boundary-entropy-the-growth-rate
requires: []
---
Let `o` be a point of `Y`. For `p, q` in `∂Y` let `t(p,q)` be their Gromov product at `o` (infinite for `p = q`), and `[o,p)` a geodesic ray. *Depth* is the distance from `o`. We use the following standard facts, with one constant `D`.

- (i) Up to the depth `t(p,q)` the points of equal depth on `[o,p)` and `[o,q)` are within `D` of each other. The points of both rays beyond this depth are within `D` of the line `(p,q)`, and every point of the line is within `D` of such a point.
- (ii) For every `δ > 0` there is an `R` such that the line `(p,q)` passes within `R` of `o` if `p` and `q` have distance at least `δ` in `∂Y`. And for every `R` there is a `δ > 0` such that `p` and `q` have distance at least `δ` if the line passes within `R` of `o`.
- (iii) For every `R` there is a bound, independent of `u`, for the number of points of `∂Y` that have pairwise Gromov products between `u-R` and `u+R`. (All balls of the same radius in `Y` can be covered by the same number of balls of radius 1.)
- (iv) For every `g` in `G` there is a `p` in `X` for which `[o,p)` passes within `D` of `go`. *Proof:* let `a` and `b` be two points of `X`. The smaller one of the Gromov products of `a` and `b` with `g^-1 o` is at most `t(a,b)` plus a constant. Let it belong to `a`. Then a ray from `g^-1 o` to `a` passes within a constant of `o`. Apply `g`, and take `p = ga`.

**Lower bound.** For each `g` in `B_n` choose `p_g` in `X` as in (iv), and a point `x_g` of `[o,p_g)` within `D` of `go`. Take from `B_n` an element `g_1` for which `x_g` has the largest depth, and delete all `g` for which `go` is within `2D` of the segment from `o` to `x_(g_1)`. From the rest take `g_2` in the same way, and so on. The depths are at most a constant times `n`. As the action is discrete, the number of `g` with `go` in a ball of radius `2D + 1` is bounded, wherever the centre is. So at most `Cn` elements are deleted at each step, and we get at least `|B_n|/(Cn)` elements `g_i`. Write `p_i, x_i` for `p_(g_i), x_(g_i)`.

Let `i < j`. If the depth of `x_j` were at most `t(p_i,p_j)`, then `x_j` would be within `D` of the point of the same depth on `[o,p_i)`. This depth is at most that of `x_i`. So `g_j o` would be within `2D` of the segment from `o` to `x_i`, and `g_j` would have been deleted. So `x_j` lies beyond the depth `t(p_i,p_j)`. In particular `p_i` and `p_j` are different, and `g_j o` is within `2D` of the line `(p_i,p_j)`. So `g_j^-1`, which is in `B_n`, moves this line to a line that passes within `2D` of `o`. By (ii) it moves `p_i` and `p_j` to a distance of at least some `δ_0`, which does not depend on `n`. So the points `p_i` are separated, and `s(n,δ_0) >= |B_n|/(Cn)`.

**Upper bound.** Let `A` be a subset of `X` in which any two points `p, q` are moved to a distance of at least `δ` by some `g` in `B_n`. By (ii) the line `(gp,gq)` passes within `R` of `o`, so the line `(p,q)` passes within `R` of `g^-1 o`. By (i) one of the two rays passes within `D' = R + D` of `g^-1 o` at a depth of at least `t(p,q)`.

For `p` in `A` let `z_p` be a point of the finite set `B_n o` within `D'` of `[o,p)` that is as far as possible from `o`. It exists, since `o` itself is in this set and on the ray. Suppose that `z_p = z_q = z` for two different points `p, q` of `A`. The point `g^-1 o` above is near one of the two rays, so by the choice of `z` we have `d(o,z) >= d(o,g^-1 o) >= t(p,q) - D'`. And `z` is within `D'` of both rays, so they are within a constant of each other at the depth `d(o,z)`, and `t(p,q) >= d(o,z) - D''`. So the points `p` in `A` with `z_p = z` have pairwise Gromov products between `d(o,z) - D''` and `d(o,z) + D'`. By (iii) their number is bounded. So `|A| <= C_δ |B_n|`. ∎

The upper bound did not use that the action is discrete.
