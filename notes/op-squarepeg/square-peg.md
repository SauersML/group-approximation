# Inscribed square problem: what was tried, what died, what is only evidence (2026-12-16)

Root claim: `op-squarepeg-every-jordan-curve` (open). Proved here: `op-squarepeg-mod2-count-lemma`, `op-squarepeg-local-index-of-wild-set`, `op-squarepeg-paired-wild-arcs`,
`op-squarepeg-cone-cut-points`, `op-squarepeg-symmetric-curves`, `op-squarepeg-locally-monotone`, `op-squarepeg-spiral-loses-odd-count`, `op-squarepeg-odd-loss-is-repaid`, `op-squarepeg-tight-coils`,
`op-squarepeg-limiting-angle`, `op-squarepeg-coils-of-a-shape`, `op-squarepeg-infinite-coils`, `op-squarepeg-winding-arms`, `op-squarepeg-odd-spiral-has-no-square`, `op-squarepeg-small-fingers`, `op-squarepeg-two-scales`. A page with a picture: `spiral-page.md`. *Cyclic* square: the corners appear along the curve in their order round the square.

## Where continuity costs something

Take simple closed polygons `c_n -> J`. Each has an odd number of cyclic squares, counted with multiplicity. If `J` has none, all of them shrink to wild points of `J` (points where `J` is not locally monotone). How many do so mod 2
is a similarity invariant of the germ of `J` at its wild set. For a proof by counting one would have to show that this invariant is always `0`. This is false: at the point of a
double spiral made of segments, `mu = 1 + 5i/12`, `nu = (-4+3i)/5`, it is `1`, and the curve even has finite length. So the count has to be combined with a quantity that sees the size of the lost squares.
For curves of finite length this is the area swept between the corners (Greene and Lobb, Asano and Ike). We know of no refereed result of this kind for curves where swept areas do not converge; there are unrefereed ones for monotone spirals, see below.

## Dead ends

1. *An integer count instead of a mod 2 count.* The rotation of the four corners reverses the orientation of the space of cyclic quadruples, so there is no integer count on a closed curve. If the curve is
   cut at one point, squares can be counted with signs; the sign of a square changes when a corner passes the cut. On the spiral germ closed by random polygons the signed counts take
   the value `0` often (separately for the two senses of the squares), so signs do not force a square either.
2. *Every wild germ loses an even number.* Refuted, see above. It is true for germs that come in similar pairs or have a half turn or a reflection symmetry (`op-squarepeg-paired-wild-arcs`).
3. *Closing the spiral without cyclic squares.* For the closed curves in `op-squarepeg-spiral-loses-odd-count` the number of cyclic squares is even, so it could be `0`. Such a curve would have finite length and would have a square by
   Asano and Ike, but none with corners in cyclic order. We looked for a closing polygon (up to six vertices, random start, then random descent on the number of squares) for about ten
   pairs `(mu, nu)`. Several hundred descents ended with four or more cyclic squares, none with fewer (two or three were reached in an early series whose cut-off at the tip was too coarse to mean anything). In a later series with up to eleven vertices, which also
   pulled two squares of opposite sign together, one closing of the spiral `mu = 1 + 8i/15`, `nu = (-5+4i)/6` had exactly two; none had zero. Evidence only, floating point,
   program `research/artifacts/op-squarepeg/closing_search.c`. For finite length zero is impossible unless there are crossed squares (`op-squarepeg-odd-loss-is-repaid`). Closed.

## Ideas not carried out (nothing here is proved)

- *Two arms with the same tangent ray.* `op-squarepeg-cone-cut-points` needs two different tangent rays. For a cusp whose arms both have cone cuts, squares with corners on both arms are not excluded. If the two arms are far apart compared with their thickness, one
  can try to show that the index is a sum of one contribution of each arm.
- *One wild point in general.* A curve without a square and with a single wild point must have index `1` there and swept areas that do not converge. If the curve has locally finite length away from that point, then by `op-squarepeg-limiting-angle` and Asano and Ike
  some arm has infinite length and its angle to the radius has no limit. By `op-squarepeg-winding-arms` that arm is not a controlled coil either. This settles the coils near a shape with a fourfold symmetry, which looked like the hardest case: a small rectangle with three corners on neighbouring turns keeps moving forward whatever the shape of the
  turns, and its action, constant up to the area of one turn, does not allow the turns to come close together and stay close or separate again. The next test case is an arm that turns back round the point again and again, or whose slope is unbounded. Changes near the point that are small compared with a square already present are harmless, see the remark below; the question is about changes that are not.

## What the unrefereed papers of December 2026 say about one wild point

Read on 2026-12-15; proofs not checked.
- V. Jandhyala, https://doi.org/10.5281/zenodo.25166552, version 2. Corollary 1.11: arms `Phi(r(t) e^{2 pi i t}) + o(r(t))` with `Phi` bi-Lipschitz, `r` non-increasing to `0`, `r(t+1)/r(t) -> 1`, contain every rectangle type in every tail. Theorem 1.13: the same for
  arms that cross each small circle once, with a bound for the turning, if they are not Liouville regular; the winding may reverse. Theorem 1.1: bounded sums of convex hull areas of disjoint arcs imply Liouville regularity. Open there: arms that return to the same radius many times.
- O. Paloviita, https://doi.org/10.5281/zenodo.24790568, version 2, and companion papers. Squares near the centre of monotone spirals with infinite swept area, and of asymptotically round ones; logarithmic spirals of pitch at least `1/4` have no square (computer-assisted). The companion report
  https://doi.org/10.5281/zenodo.24785073 lists routes that failed, among them a bound for the size of a square by its action.
So spirals with infinite swept area and monotone radius are no candidates for a counterexample, if these papers are right; for arms that become tangential to the circles this is proved here (`op-squarepeg-tight-coils`).

- O. Paloviita, *A non-regular arc with no inscribed square*, https://doi.org/10.5281/zenodo.24785004, read 2026-12-16: an arc, `C^1` off one point, with infinitely many tightly wound beads, not Liouville regular, without squares near the point (computer-assisted). Remark 22: closed curves that leave the point along the axis of the beads have a square. Question 3 of Section 6: does every Jordan curve
  through such a point have one?

## The four-curve theorem on the smallest arm that turns back once

**The theorem.** L. Valerio, arXiv:2610.21076v2, Theorem 1.2: four simple closed polygons `sigma_1, ..., sigma_4` in the flat cylinder `(R/Z) x R`, each isotopic to the circle `y = 0`, with areas `A_1 - A_2 + A_3 - A_4 = 0`, `A_j` the integral of `y dx`, jointly inscribe a square: there are `x, y, a, b` with `(x, y)` on `sigma_1`, `(x+a, y+b)` on `sigma_2`, `(x+a-b, y+a+b)` on `sigma_3`, `(x-b, y+a)` on `sigma_4`. The square may be a point, `a = b = 0`.

**The hope.** Near a bad point an arm that goes round the point in a thin ring looks like an arm in this cylinder, `x` the angle and `y` the height. Cut out four laps, close them, and apply the theorem. It needs no common direction of the laps.

**The smallest arm.** Let `N >= 2` and let `h, l: [0, N] -> (0, oo)` be `C^1`. The arm goes in along `U = {(p, h(p))}`, turns back near `p = N` by some piece that is not specified here, and goes out along `L = {(p, -l(p))}`, `p` taken mod `1`. Let `d < 1/16` be the largest height. For `k = 0, 1, ...` put `s_{2k}(p) = h(p + k)` and `s_{2k+1}(p) = l(p + k)`, defined for `0 <= p + k <= N`, so that `p` may be negative. Suppose

(S) `|h'|, |l'| < 1`, and `3 s_j(p'') < s_i(p) |s_i'(p')|` for all `i < j` and all `p, p', p''` at distance at most `4d` from each other at which these are defined.

An example is `h(p) = exp(-5 * 16^p)`, `l(p) = exp(-5 * 16^(p + 1/2))`, with `d = e^(-5)`.

**1. `U u L` contains no square.** The four heights of a square satisfy `y_0 + y_2 = y_1 + y_3`. They are at most `d` in modulus, so `|a|, |b| <= 2d`, and the angles of the corners differ by at most `4d`. Lift the angles so that they all lie in `(-4d, 1)`. Lift the angles so that they all lie in `(-4d, 1)`. So each corner lies on one of the strands `s_0, -s_1, s_2, -s_3, ...` over a short interval. By (S) a later strand has less than a third of the height of an earlier one. Let `s` be the earliest strand that carries a corner, say corner `0`.

- *Neither neighbour is on `s`.* Then `|y_1 + y_3| < (2/3)|y_0|`. If corner `2` is on `s`, `y_2` has the sign of `y_0`; otherwise `|y_2| < |y_0|/3`. In both cases `|y_0 + y_2| > (2/3)|y_0|`. Contradiction.
- *At least three corners are on `s`.* They form a right angle, but `s` is a graph with slope less than `1` in modulus. Contradiction.
- *Exactly two neighbouring corners are on `s`*, say `0` and `1`; put `(p, q)` for their difference. The other two corners differ from them by `(q, -p)` or `(-q, p)`. So `|p| = |y_0 - y_3| > (2/3)|y_0|`, and `|q| = |p| |s'(xi)|` for some `xi` between them. But `|q| = |y_1 - y_0| = |y_2 - y_3| <= |y_2| + |y_3|`, which is less than `(2/3)|y_0||s'(xi)|` by (S). Contradiction.

**2. What the theorem gives.** Take four closed curves that satisfy its hypotheses and have no point common to all four, each made of a piece of `U u L` and a closing piece. (Curves that are not polygons are approximated by polygons that also satisfy the area condition.) The square of the theorem is then not a point, and by 1 *it has a corner off `U u L`, that is, on a closing piece*. This holds for every way of closing the laps.

For laps that are all closed by vertical segments over the same angle the area condition is already a strong restriction. The area of a later lap has less than a third of the modulus of the area of an earlier one. So, as in the first case of 1, the earliest lap must occur equally often on both sides, and then the other two laps are equal: two laps, each used twice, in neighbouring places.

**The step where it breaks** is the first one: a lap of the arm is not closed. Along a step as long as the side of the square the earliest strand drops by more than the later strands can make up; this is the third case in 1. A closed curve has to climb back somewhere, and here only the closing piece does. A version of the theorem for arcs would need a hypothesis that excludes this arm. (Statements 1 and 2 were checked by a second AI agent, op-squarepeg-rev15.)

**A second loss, not examined further.** In the plane the ring is not flat. Polar coordinates carry small squares only approximately to squares, and the theorem is about exact ones.

## Small changes near the point are harmless, for a trivial reason

*Remark (a referee's observation, 2026-12-16).* Let `J_0` be a Jordan curve of finite length through `x`, and let `J` be a Jordan curve through `x` that agrees with `J_0` outside a disc `B(x, b)`. By Asano and Ike `J_0` contains a square `Q`. If `b` is smaller than the distance from `x` to every corner of `Q` other than `x`, then `Q` lies on `J`. What `J` does in the disc plays no part: it may wind round `x` and turn back at every scale. The same holds if the change is made at a later stage, to a curve `J_m` of finite length already built.

We first proved this by a longer argument with limits and took it for progress on arms that turn back at every scale. It is not. The same remark covers item 1 of `op-squarepeg-small-fingers`, unless every square of `J_0` has a corner at one of the points `c_m`; it does not cover items 2 and 3 there. So in a counterexample with one bad point `x` the following holds for every `b > 0`, for every curve of finite length that agrees with `J` outside `B(x, b)`: each of its squares has a corner in `B(x, b)` that is not on `J`. The difficulty is in changes that hit every square seen so far.

## One turning back, at moderate speed, already gives a square

*(Found by the referee op-squarepeg-rev16, 2026-12-16; checked by hand.)* Let an arm go round `0` in a thin ring, turn back once, and go round the other way, with the radius moving at constant speed against the angle: near the turning point it is `(1 + e g) exp(-i|g|)`, up to scale and reflection, with `|g| <= 4 pi`. The four points with `g = 2 pi, 7 pi/2, pi, -pi/2` have the angles `0, pi/2, pi, 3 pi/2` and the radii `1 + 2 pi e, 1 + 3.5 pi e, 1 + pi e, 1 - 0.5 pi e`. So the sums of opposite radii agree, and to first order in `e` the points form a square. For small `e > 0` there is an exact one: write the corners as
`(1 + e rho) i^k exp(i s) (1 + e (-i)^k (x + iy))`; divided by `e`, the four equations become at `e = 0`: `rho + x = 2 pi - s`, `rho + y = 7 pi/2 - s`, `rho - x = pi - s`, `rho - y = -pi/2 + s`. This linear system has exactly one solution, `s = 0, rho = 3 pi/2, x = pi/2, y = 2 pi`, and the implicit function theorem applies.

So an arm that turns back in this way is no place for a curve without squares, whatever happens nearer to the point. V. Jandhyala's Theorem 1.13 (see below) says much more, for arms that cross each small circle once with turning bounded by a power. A turning back without a square needs laps that close in on the turning circle faster and faster, as in the section on the four-curve theorem and in Paloviita's arc.

## A loose test that looked like squares

First version of the check for `op-squarepeg-odd-spiral-has-no-square`: the case of one corner near the centre was tested with interval bounds, one condition at a time, and 56 of 77064 cases stayed undecided. In the cases looked at the two edges next to that corner are nearly perpendicular, so their conditions determine the square badly and the bounds are useless; the candidate points lie far
outside the edges. A short argument with angles replaced this part of the check.

## Numerical check of the coil theorem

`research/artifacts/op-squarepeg/coil_check.py`: for `g = t^(-1/2)` and `g = t^(-1)`, also with oscillating radius, and for two shapes of rectangles, the sign change of `E` was found in every case, and the four corners lie on the arm up to `3e-15`. Evidence only.

`research/artifacts/op-squarepeg/fourfold_check.py`: small rectangles that slide along four neighbouring turns of `r = t^(-1/2) (1 + cos(4t)/20)`. For the turns `0, 3, 8, 4` counted from the first corner, 14 turns beginning with turn 12 contain 36 squares, the first near turn 21.6 with side about a tenth of the radius, corners on the arm up to `1e-15`; the same number of
rectangles with diagonals at the angle `1.0`. For `r = t^(-1/2)` and the same turns there is none in this range. Evidence only; the statement itself is proved in `op-squarepeg-infinite-coils`.

## Literature

Checked 2026-12-15, see the claims with `-source` routes. Not used as premises: unrefereed manuscripts on Zenodo of 2025 and 2026, among them a collection by O. Paloviita (https://doi.org/10.5281/zenodo.24785018 and
related records) with many necessary conditions for a counterexample.

## Reviews

After the reviews of the proofs a few clarifying sentences asked for by the referees were added; these edits were checked separately by op-squarepeg-rev5. Later only wording in remarks was changed.
