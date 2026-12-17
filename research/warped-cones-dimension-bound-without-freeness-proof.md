---
rg: 2
id: warped-cones-dimension-bound-without-freeness-proof
kind: route
title: "A set of small diameter in the warped metric lies in a bounded number of small balls, so chains cut a cover of the warped cone into a fine cover of the space"
target: warped-cones-dimension-bound-without-freeness
requires: []
---

Let `Y` be a compact metric space with metric `d`, and let a group `Γ` with a finite symmetric generating set `S` act on `Y` by homeomorphisms. The *warped cone* `O_Γ Y` is the family of the metric spaces `(Y, d_t)`, `t > 0`. Here `d_t` is the largest metric with `d_t(x,y) <= t d(x,y)` and `d_t(y, s y) <= 1` for `s ∈ S`. Its asymptotic dimension is that of the family, uniformly in `t`.

We show: `dim Y <= asdim O_Γ Y`, and `dim_AN Y <= asdim O_Γ Y` if each generator acts by a Lipschitz map.

*Proof.* Let `k = asdim O_Γ Y` be finite. There is a number `s >= 1` such that for every `t` the space `Y` is covered by `k + 1` families of sets, where two different sets in the same family have `d_t`-distance at least 1, and all sets have `d_t`-diameter less than `s - 1`. Let `N` be the number of elements of length at most `s` in `Γ`.

*A set of small `d_t`-diameter lies in few small `d`-balls.* Let `d_t(y,u) < s`. Then `u` is reached from `y` by a path that uses at most `s` generators and, between them, jumps whose `d`-lengths have sum at most `s/t`. Let `g` be the product of these generators. The products of at most `s` generators are finitely many uniformly continuous maps. So `d(u, g y) < δ_t`, where `δ_t >= 1/t` depends only on `s` and `t`, and `δ_t -> 0` for `t -> ∞`. So each set of `d_t`-diameter less than `s` lies in at most `N` balls of `d`-radius `δ_t`.

*First part.* Replace each set `U` of the cover by the set `U'` of all `x` with `d_t(x,U) < 1/3`. It is open for `d`, since `d_t <= t d`. The sets `U'` of one family are still disjoint, and their `d_t`-diameter is less than `s`. Cut each `U'` into its classes for chains in `U'` with steps of `d`-length less than `δ_t`. The classes are open and disjoint. Each class lies in at most `N` balls of radius `δ_t`, and a chain passes from ball to ball with steps shorter than `δ_t`. So its `d`-diameter is at most `3N δ_t`. For each `t` we have an open cover of `Y` by `k + 1` families of disjoint sets, so of order at most `k + 1`, and the diameters tend to 0 for `t -> ∞`. So `dim Y <= k`.

*Second part.* If the generators are Lipschitz, then `δ_t <= C/t` with a constant `C >= 1`. Take the original sets `U`, and cut them into classes for chains with steps of `d`-length less than `1/t`. Different classes of the same `U` have `d`-distance at least `1/t`. So do different sets of the same family, since `d_t <= t d`. The diameter of a class is at most `3NC/t`. So for each scale `1/t` there are `k + 1` families of sets with distance at least `1/t` and diameter at most `3NC/t` that cover `Y`. This is the definition of `dim_AN Y <= k`. ∎
