---
rg: 2
id: stationary-fields-with-divergence-one-by-direction-proof
kind: route
title: "Count what leaves a box with well chosen sides; and send everything to the corners of nested boxes"
target: stationary-fields-with-divergence-one-by-direction
requires: []
---

The notation is that of the claim.

**The lower bound.** Let `v` be stationary with divergence 1, let `v_i` be its value on an edge in direction `i`, and suppose that `E |v_i|^(p_i)` is finite for all `i`, and that `sum_i (1 - p_i) <= 1`. Choose `b_i >= 1 - p_i` with `sum_i b_i = 1`. For large `m` take a box whose side in direction `i` has `a_i` points, `a_i` between `m^(b_i)` and `2 m^(b_i)`. It has at least `m` and at most `2^d m` points; let `n` be their number. The flow out of the box is `n`, and in direction `i` it leaves through `2n/a_i` edges. If one of these values is at least `n` in absolute value, it is so after we replace it by the minimum with `n`. So in all cases, after taking means and dividing by `n`,

```text
1  <=  sum_i (2/a_i) E min(|v_i|, n).
```

The functions `n^(-(1 - p_i)) min(|v_i|, n)` tend to 0 for `n -> ∞`, and they are at most `|v_i|^(p_i)`. By dominated convergence their means tend to 0. And `1/a_i <= m^(-b_i) <= C n^(-(1 - p_i))`. So the right side tends to 0. Contradiction.

**The upper bound.** Let `sum_i (1 - p_i) > 1`. Choose whole numbers `k_i >= 1` with sum `K` and `k_i / K < 1 - p_i` for all `i`. Let `a_i(n) = 2^(k_i n)`, and let `G_0 = Z^d`, and `G_n` a coset of the group of all `z` with `z_i` divisible by `a_i(n)` for all `i`. Given `G_n`, choose `G_(n+1)` uniformly among the finitely many cosets of level `n + 1` that lie in `G_n`, independently for all `n`. Then `G_n` is a uniformly random coset for each `n`, and the law of the whole sequence is invariant under `Z^d`. The density of `G_n` is `2^(-Kn)`, so almost surely every point lies in only finitely many `G_n`.

*The parent of a point `y`.* Let `n + 1` be the least level with `y` not in `G_(n+1)`. Say that the coordinate `i` of `y` *fits* level `n + 1` if it agrees with the coordinate `i` of the points of `G_(n+1)` modulo `a_i(n+1)`. Take the first coordinate that does not fit, and lower it by 1. This is the parent of `y`.

*Where a point goes.* Let `y` be in `G_n` and not in `G_(n+1)`. We claim that its line of ancestors lowers the first coordinate until it fits level `n + 1`, then the second, and so on, until it reaches a point of `G_(n+1)`. Let `z` be a point on this way, while the coordinate `i` is lowered. The coordinates before `i` fit level `n + 1`, so they fit all lower levels. The coordinates after `i` are those of `y`, so they fit level `n` and all lower levels. If `z` is in `G_n`, then `n + 1` is its least level, and `i` is its first coordinate that does not fit. If `z` is not in `G_n`, its least level is at most `n`, and only the coordinate `i` can fail to fit there. In both cases the parent of `z` lowers the coordinate `i`. This proves the claim. So every line of ancestors reaches `G_1, G_2, ...` one after the other, and the parents form a forest without circles, because each step lowers the sum of the coordinates.

*The traffic.* Let every point send one unit along its line of ancestors for ever. Then the edge from `y` to its parent carries `D(y)` units, the number of descendants of `y` with `y` itself, and the divergence is 1 if `D` is finite. Cut the way of each unit into *steps*: step `n` leads from `G_n` to `G_(n+1)`. Step `j` lowers the coordinate `i` by at most `a_i(j+1) - a_i(j)`; for `j = 0, ..., n` this adds up to `a_i(n+1) - 1`. So all units that are in one point of `G_(n+1)` after step `n` come from one box with sides `a_i(n+1)`. From an edge on, all units have the same way, so those that use it in step `n` reach the same point of `G_(n+1)`. So in step `n` an edge carries at most `2^(K(n+1))` units. The edges in direction `i` that are used in step `n` lie on lines whose coordinates before `i` fit level `n + 1`, and whose coordinates after `i` fit level `n`. The share of these lines is at most

```text
product over j < i of 1/a_j(n+1), times product over j > i of 1/a_j(n)   <=   2^(k_i (n+1)) 2^K / 2^(K(n+1)).
```

So step `n` contributes to `E |v_i|^(p_i)` at most a constant times `2^((n+1) (k_i - K(1 - p_i)))`. The exponent is negative, and `(a + b)^p <= a^p + b^p` for `p <= 1`, so the sum over `n` is finite. In particular the traffic on almost every edge is finite, and so is `D`. And `D(y)` is the traffic on one of the `d` edges below `y`, so for `p_1 = ... = p_d = p` the mean of `D^p` is finite.

*One end.* Every vertex has finitely many descendants. So a path that never turns back and once goes from a parent to a child would have to end. So every infinite path of this kind goes only to parents, and two such paths in one tree meet. So each tree has exactly one end.

*All `p < 1 - 1/d` at once.* For `k_1 = ... = k_d = 1` the condition is `p_i < 1 - 1/d`, and the forest does not depend on the `p_i`. QED
