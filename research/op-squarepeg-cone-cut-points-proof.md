---
rg: 2
id: op-squarepeg-cone-cut-points-proof
kind: route
title: Straight chords at the cuts carry no small squares, because sides of a square are perpendicular and a quarter plane is too narrow
target: op-squarepeg-cone-cut-points
requires: [op-squarepeg-mod2-count-lemma, op-squarepeg-local-index-of-wild-set]
---
**Item 2 follows from item 1.** Let `B` be finite, all points cone cut points. If `J` has cyclic squares of arbitrarily small size, we are done. Otherwise `J` has no cyclic square of size `<= e0` for some
`e0 > 0`; by item 1 and additivity `i_J(B) = 0`, and by the consequences in `op-squarepeg-local-index-of-wild-set` `J` has a cyclic square. (For empty `B` this is item 3 of the count lemma.)

**Item 1.** Let `t0 = 0` and `x = 0` (translate). Let `s_k -> 0+` be the cuts on the right, `p_k = J(s_k)`, with cones `K_k`, valid up to `t1 > 0`; let `s'_k -> 0-` be those on the left, `q_k = J(s'_k)`, with
cones `K'_k`, valid down to `t1' < 0`. Decrease `t1, |t1'|` so that `[t1', t1]` contains no point of `B` except `0`. We construct simple inscribed polygons of `J` with mesh tending to `0` that have no small cyclic squares near `t0`. By property 1 of
the index this gives `i_J({t0}) = 0`.

**Polygons.** Let `T_k` be the closed arc of `T` from `s_k` to `s'_k` that does not contain `0`. For `h > 0` let `c_{k,h}` be the closed polygon with the vertices `0, p_k`, then the vertices of a shortest chain with chords `<= h` on
`T_k` (item 5 of the count lemma), the last being `q_k`, and back to `0`. Its vertices are on `J`, in cyclic order.

*It is simple for `k >= k0` and `h <= h(k)`.* The part over `T_k` is simple by item 5. For large `k`, `[0,p_k]` meets `J(T_k)` only in `p_k`: for `s_k < t <= t1` the point `J(t)` is in
`p_k + K_k`, and the points `p_k - l p_k`, `0 < l <= 1`, are in `p_k - K_k`, which is disjoint from `p_k + K_k` (an open cone with opening 90 degrees is disjoint from its negative); for `t` in `[t1', s'_k]` close to `0`, `J(t)` has a direction close to
`u_-`, while `p_k` has a direction close to `u_+`; and the other values `J(t)`, `t` in `T_k`, have a distance from `0` bounded below, while `p_k -> 0`. The same holds for `[0,q_k]`. The two segments meet only in `0`, since for large `k`
their directions are different. Now fix such a `k`. Edges of the chain with both parameters in `[s_k, t1]` have both ends in the convex set `(p_k + K_k) u {p_k}` (it is convex), so they do not meet `[0,p_k)`. The arc
`J` over the rest of `T_k` with a little more, that is over `T_k` without `[s_k, t1)`, is compact and has a positive distance from `[0,p_k]`; so for small `h` the other edges, which are close to it or have both ends
near `J(t1)`, do not meet `[0,p_k]` either. The same holds for `[0,q_k]`.

*Squares with all parameters in `T_k`.* Let `N` be a closed arc about `0` inside `(t1', t1)`. For fixed `k` and all small `h` the polygon `c_{k,h}` has no cyclic square of size `<= e0` with all four parameters in
`T_k n N`. Otherwise take such squares for `h -> 0`. On `T_k` the polygons converge to `J` uniformly. A limit is a cyclic square of `J` of size `<= e0`, which does not exist, or all four parameters tend to one
point `y` of `T_k n N`, which is good since `y != 0`. There is `v` such that `J.v` is strictly monotone near `y`, and so is `c_{k,h}.v` on the part of `T_k` near `y` for small `h`, because its vertices there
are values of `J` at increasing parameters. This is impossible for the four corners of a cyclic square (Step 3 in the proof of the count lemma).

So we can choose `h_k <= 1/k` such that `c_k = c_{k,h_k}` is simple, has no cyclic square of size `<= e0` with all parameters in `T_k n N`, and has all steps on `T_k` at most `1/k` (item 5 for the arc `T_k` with `k` fixed). So the mesh of `c_k` tends to `0`. (The parametrisation is affine on each step; the segments
`[0,p_k]`, `[0,q_k]` belong to the steps `[0,s_k]`, `[s'_k,0]`.)

**Claim.** For every `e <= e0` and all large `k` the polygon `c_k` has no cyclic square of size `<= e` with all parameters in `N`.

Suppose that for infinitely many `k` there is such a square `Q_k`, with corners `z_0, z_1, z_2, z_3` in cyclic order (all depending on `k`). *It shrinks to `0`:* a limit of non-zero size would be a cyclic square of `J` of size `<= e0`. So for a subsequence the
parameters tend to one point `y` of `N`. If `y != 0`, then `y` is good, and we have a contradiction as before. So the parameters tend to `0` and the corners to `x = 0`. By the choice of `h_k` at least one corner
is on `[0,p_k)` or on `[0,q_k)`.

*Directions.* Let `0 < eps < pi/2`. There is `d > 0` such that `J(t)` is in the closed convex cone `V_+` of all vectors at an angle `<= eps` from `u_+` for `0 < t < d`, and in the cone `V_-` about `u_-` for `-d < t < 0`. For large `k` all vertices of `c_k` with parameters in
`[0, d)` are in `V_+` and so are the edges between them; the same holds on the left. So for large `k` each corner of `Q_k` is in `V_+` if its parameter is `>= 0` and in `V_-` if it is `<= 0`. We call these the right and the left arm.

*Rescaling.* Let `r_k > 0` be the largest `|z_j|`. For a subsequence `Q_k/r_k` converges to `(w_0, w_1, w_2, w_3)`, which is a square or a single point; its corners are on the ray `R_+ = {l u_+ : l >= 0}` or on `R_- = {l u_- : l >= 0}`,
those of the right arm on `R_+`, those of the left arm on `R_-`, and one of them has modulus `1`. (For a subsequence the assignment of the corners to the arms does not change.)

(i) *The limit is a square.* Three corners of a square are not on a line. So two corners belong to the right arm and two to the left arm. In the cyclic order along `c_k` the corners of the right arm are
consecutive. So the corners on `R_+` are neighbours in the square, and so are those on `R_-`. The lines through them contain opposite sides of the square, so they are parallel and different. But both
lines contain `0`. Contradiction.

(ii) *The limit is a point `w`*, `|w| = 1`. As `u_+ != u_-`, it is on only one of the rays, say on `R_+`; so for large `k` no corner belongs to the left arm (a corner belonging to it would have its limit on `R_-`), and all four parameters are `> 0`. One of the corners is on `[0,p_k)`; none is on the
left segment. Number the corners by increasing parameter; this is still their cyclic order in the square up to a cyclic change of the numbering. For large `k` all parameters are `< t1`, so each corner is on `(0,p_k)` or in `(p_k + K_k) u {p_k}`. Write `m = p_k`, a vector in `K_k`. Let `j >= 1` be the number of corners on `(0,p_k)`; these are
`z_0, ..., z_{j-1}`. As three corners are not on a line, `j <= 2`.

If `j = 1`, then `z_0 = p_k - l m` with `0 < l < 1`, and `z_1 - z_0`, `z_3 - z_0` are of the form `l m + g` with `g` in `K_k` or `g = 0`. So both are in `K_k`, and the angle between them is less than 90 degrees. But they are the two sides
of the square at the corner `z_0`. Contradiction.

If `j = 2`, then `z_1 - z_0` is a positive multiple of `m`, since the parameter increases from `0` to `p_k` along the segment, so it is in `K_k`; and `z_2 - z_1 = l m + g` as before is in `K_k`. The angle between them is less than 90 degrees. But they are
consecutive sides of a square, which are perpendicular. Contradiction.

On the left arm the argument is the same with `q_k`, `K'_k` and the reversed order. This proves the claim.

**End.** `t0` is isolated in `B`, so `K = {t0}` is relatively open and closed in `B`, and the interior of `N` is a neighbourhood of it whose closure does not meet the rest of `B`. By property 1 of the index, applied to the sequence `c_k` and a small `e`, `i_J({t0})` is the count of an empty
set of squares, `0`.
