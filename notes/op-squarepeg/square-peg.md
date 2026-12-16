# Inscribed square problem: what was tried, what died, what is only evidence (2026-12-16)

Root claim: `op-squarepeg-every-jordan-curve` (open). Proved here: `op-squarepeg-mod2-count-lemma`, `op-squarepeg-local-index-of-wild-set`, `op-squarepeg-paired-wild-arcs`,
`op-squarepeg-cone-cut-points`, `op-squarepeg-symmetric-curves`, `op-squarepeg-locally-monotone`, `op-squarepeg-spiral-loses-odd-count`, `op-squarepeg-odd-loss-is-repaid`, `op-squarepeg-tight-coils`,
`op-squarepeg-limiting-angle`, `op-squarepeg-coils-of-a-shape`, `op-squarepeg-infinite-coils`, `op-squarepeg-winding-arms`, `op-squarepeg-odd-spiral-has-no-square`, `op-squarepeg-small-fingers`. A page with a picture: `spiral-page.md`. *Cyclic* square: the corners appear along the curve in their order round the square.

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
  turns, and its action, constant up to the area of one turn, does not allow the turns to come close together and stay close or separate again. The next test case is an arm that turns back round the point again and again, or whose slope is unbounded. Small fingers away from the point are settled by `op-squarepeg-small-fingers`; fingers that go round the point are not.

## What the unrefereed papers of December 2026 say about one wild point

Read on 2026-12-15; proofs not checked.
- V. Jandhyala, https://doi.org/10.5281/zenodo.25166552, version 2. Corollary 1.11: arms `Phi(r(t) e^{2 pi i t}) + o(r(t))` with `Phi` bi-Lipschitz, `r` non-increasing to `0`, `r(t+1)/r(t) -> 1`, contain every rectangle type in every tail. Theorem 1.13: the same for
  arms that cross each small circle once, with a bound for the turning, if they are not Liouville regular; the winding may reverse. Theorem 1.1: bounded sums of convex hull areas of disjoint arcs imply Liouville regularity. Open there: arms that return to the same radius many times.
- O. Paloviita, https://doi.org/10.5281/zenodo.24790568, version 2, and companion papers. Squares near the centre of monotone spirals with infinite swept area, and of asymptotically round ones; logarithmic spirals of pitch at least `1/4` have no square (computer-assisted). The companion report
  https://doi.org/10.5281/zenodo.24785073 lists routes that failed, among them a bound for the size of a square by its action.
So spirals with infinite swept area and monotone radius are no candidates for a counterexample, if these papers are right; for arms that become tangential to the circles this is proved here (`op-squarepeg-tight-coils`).

- O. Paloviita, *A non-regular arc with no inscribed square*, https://doi.org/10.5281/zenodo.24785004, read 2026-12-16: an arc, `C^1` off one point, with infinitely many tightly wound beads, not Liouville regular, without squares near the point (computer-assisted). Remark 22: closed curves that leave the point along the axis of the beads have a square. Question 3 of Section 6: does every Jordan curve
  through such a point have one?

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
