VERDICT: correct
REVIEWER: op-squarepeg-rev7
PROVER: op-squarepeg

Scope: the statement, the remarks and every step of the proof, read line by line. `op-squarepeg-mod2-count-lemma` and
`op-squarepeg-local-index-of-wild-set` are taken as proved; I checked only that what is quoted is what they say. I found no
gap. Three small wording points are listed at the end; the first one is worth a half-sentence in the proof.

## What was checked, by hand

**Quotations.** Item 5 of the count lemma is stated for a Jordan arc on `[a,b]` with both ends as vertices, which is the form used on `T_k`.
Step 3 of its proof needs only that the four parameters are increasing on an interval on which `c.v` is strictly monotone; it also works on
a half-open interval, which is needed when the limit `y` is the end `s_k` or `s'_k` of `T_k`. Property 1 of the index asks for an open neighbourhood whose
closure misses `B \ K`, a small `e`, and *every* sequence of *simple* inscribed polygons with mesh tending to `0`. The interior of `N`, `e <= min(e0,e1)` and
`c_k` satisfy this (the vertex `0 = J(t0)` is on `J`, the order is cyclic). The standing assumption of the index, no cyclic square of size `<= e0`, is
the assumption of item 1. Item 2 uses additivity over the finitely many points and the first consequence, as stated there.

**Simplicity.** `K_k` is an open quarter plane, so `K_k` and `-K_k` are disjoint, and `(p_k + K_k) u {p_k}` is convex and misses `[0,p_k)`. The three
ranges of `t` in `T_k` (up to `t1`; near `0` on the other side; the rest) cover everything, and `u_+ != u_-` is used for the second one and for the two
segments. The edges with an end over `(t1, s'_k]` are within `h` of a compact set disjoint from `[0,p_k]`; all other edges are in the convex set. So
the order "first `k`, then `h` small depending on `k`" is right, and nothing is asked of `h` before `k` is fixed.

**The later part of the arm.** `t1` in the definition does not depend on `k`, so it can be decreased once and `N` fixed inside `(t1',t1)`. The cone of the cut `s_k`
is only used for `t > s_k`. Between two cuts the arm may turn back towards `x`, may go beyond `p_k` and come back to it, and may cross the segment
`[0,p_k]`: this part is not in `c_k`. The proof never uses that `|J|` is monotone or that the part before `s_k` avoids the segment.

**Squares away from the chords.** For fixed `k` and `h -> 0` a limit of non-zero size is a zero of `F_J` in `Ybar` with non-zero diameter, so it is in `Y` and
is a cyclic square of `J` of size `<= e0`. Otherwise the parameters have one limit `y`, by injectivity, and `y != 0` as `0` is not in `T_k`. Correct.

**Rescaling.** `r_k > 0` because the four corners are different. The limit is a square with the same order of corners, or a point. As `eps` is arbitrary, the
limits are exactly on `R_+` or `R_-`. The two limit cases are complete.

- Corner exactly at parameter `0`: in case (i) it may be counted to either arm; each arm still has at most two corners, so the split is 2 and 2, and
  the contradiction does not depend on the choice. In case (ii) its limit would be `0`, not `w`, so it does not occur.
- Corner exactly at a cut point: it is in `(p_k + K_k) u {p_k}`, and `g = 0` is allowed in `l m + g` because `l > 0` and `m` is in `K_k`. If all corners are at
  or after the cut, all parameters are in `T_k`, which is excluded by the choice of `h_k`.
- Case (i), both segments or both arms: the parameters are in an arc about `0`, so the two corners of an arm are consecutive. Two different points of a ray from
  `0` span a line through `0`. Two such lines have the common point `0`, also when `u_- = -u_+` and they coincide; opposite sides of a square lie
  on disjoint lines. So opposite rays and rays at a small angle are covered. (For rays at a small angle only the threshold for `k` gets larger.)
- Case (ii): `w` is on one ray only since `|w| = 1`. With `j = 1` the two sides at `z_0`, with `j = 2` the sides `z_1 - z_0` and `z_2 - z_1`, are both in the open quarter
  plane `K_k`, where angles are less than 90 degrees. `j >= 3` is impossible on a line, `j = 0` by the choice of `h_k`. It is essential that the same cone contains `p_k - x` and
  the later arm; the definition says so.

**Left arm.** Numbering by decreasing parameter reverses the cyclic order. It is again an order round the square, so consecutive corners are still neighbours.

**Attempts at a counterexample.** (a) One straight arm: every point near `x` is a cut on that side. (b) Sparse cuts: only `s_k -> 0` is used, not the ratio of
successive cuts. (c) Hairpin arms: see above. (d) Beads: discs with centres `a_j` on the ray and radii `rho_j` with `rho_j/a_j -> 0`, a smooth double spiral in each, segments
between them; points between the beads are cuts if they are farther than `sqrt(2) rho_j` from the centres of the later discs. The number of turns is free, so infinite
length does occur, and the curve is locally monotone except at `x`. Nothing in the proof depends on the number of turns. (e) The spiral of
`op-squarepeg-spiral-loses-odd-count` has index 1 but no tangent rays, so there is no conflict.

**Numerical test** (own script, enumeration of all cyclic squares over quadruples of edges; it gives an odd total for 12 random simple polygons). 250 random
arms with a correct cut: no cyclic square has a corner on the chord. 250 arms for which the quarter plane is too narrow: 27 such squares, so the
cone condition is really used. Two random zigzag arms with cuts, angles 10, 30, 60, 90, 120, 180 and -179 degrees between the rays: with directions within 0.01 of the rays
no squares on the chords; for the angles 10 and 30 some appear when the directions are less close to the rays (within 0.2, and for 10 degrees also 0.05). This
agrees with the proof, which claims it only for large `k`.

## Remarks of the statement

- "In words": right; `x - J(s_k)` is in `-K_k`.
- `C^1` side: right. `J(t) - J(s)` is an integral of `J'`, so for `t0 <= s < t <= t1` it is within a small angle of `J'(t0)`; every `s` near `t0` is a cut, with one cone for all.
- "No bound on length, variation or swept area": right, see (d).
- "The condition `u_+ != u_-` is used": right, in the simplicity, in (i) and in (ii).
- "There the conclusion can fail": right for item 1 (index 1 for the spiral).

## Weakest point and suggested wording (none changes the verdict)

1. Lines 31-32, "The mesh of `c_k` tends to `0`". This does not follow from `h_k -> 0` alone. If `h_k` were larger than `|p_k - q_k|`, the shortest chain on `T_k` would be
   the single step from `p_k` to `q_k`. It follows if `h_k` is small depending on `k`, which is how it is chosen: for fixed `k` the steps on the arc `T_k` are at most `w(h)` for that arc, and this tends to `0`
   with `h`. Suggested: "choose `h_k <= 1/k` so small that also all steps on `T_k` are at most `1/k` (item 5 for the arc `T_k`)".
2. Statement, Remarks, "Between the cuts the arms are arbitrary as long as they are locally monotone and stay close to the ray". The arm after a cut must also stay in the quarter plane
   of that cut, so the piece between two cuts is restricted by all cuts nearer to `x`. Suggested: add "and stay in the quarter planes of the cuts nearer to `x`".
3. Line 40, "Let `eps > 0`": `eps < pi/2` is meant, so that `V_+` is convex.
