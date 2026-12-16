# Inscribed square problem: what was tried, what died, what is only evidence (2026-12-15)

Root claim: `op-squarepeg-every-jordan-curve` (open). Proved here: `op-squarepeg-mod2-count-lemma`, `op-squarepeg-local-index-of-wild-set`, `op-squarepeg-paired-wild-arcs`,
`op-squarepeg-symmetric-curves`, `op-squarepeg-locally-monotone`, `op-squarepeg-spiral-loses-odd-count`. *Cyclic* square: the corners appear along the curve in their order round the square.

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
   pairs `(mu, nu)`. Several hundred descents ended with four or more cyclic squares, none with fewer (two or three were reached in an early series whose cut-off at the tip was too coarse to mean anything). Evidence only, floating point,
   program `research/artifacts/op-squarepeg/closing_search.c`. We have no proof that four are needed and no reason why. Not continued.

## Ideas not carried out (nothing here is proved)

- *Cone cuts.* If each arm at a wild point has cut points tending to it at which the rest of the arm towards the point stays in a cone of opening less than a right angle, and the two arms have different tangent rays, then cutting there with
  straight chords should create no small squares, so the germ should lose an even number. This would settle one wild point of this kind.
- *One wild point in general.* A curve without a square and with a single wild point must have index `1` there and swept areas that do not converge. A spiral with infinite swept area and
  index `1` is the simplest germ for which neither method says anything. This is the best next target. Read first the unrefereed papers https://zenodo.org/records/25166552 and https://zenodo.org/records/24790568 (December 2026), which claim squares near the centre of monotone spirals with infinite swept area; we did not check them. If they are right, a
candidate for a counterexample needs arms that turn back again and again.

## Literature

Checked 2026-12-15, see the claims with `-source` routes. Not used as premises: unrefereed manuscripts on Zenodo of 2025 and 2026, among them a collection by O. Paloviita (https://doi.org/10.5281/zenodo.24785018 and
related records) with many necessary conditions for a counterexample.

## Reviews

After the reviews of the proofs a few clarifying sentences asked for by the referees were added; these edits were checked separately by op-squarepeg-rev5. Later only wording in remarks was changed.
