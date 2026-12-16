---
rg: 2
id: op-squarepeg-every-jordan-curve
kind: claim
root: true
title: Every continuous simple closed curve in the plane contains the four corners of a square
---
**Statement (Toeplitz 1911, open).** Let `J: R/Z -> R^2` be continuous and injective. Then there are four points
of `J` that are the corners of a square of positive side.

**Status, literature checked 2026-12-15.** Open. We found no accepted proof and no counterexample. Some unrefereed
manuscripts of 2025 and 2026 claim a full proof; nothing here relies on them. A collection of unrefereed papers of December 2026 on
Zenodo (O. Paloviita, for example https://doi.org/10.5281/zenodo.24785018) lists many necessary conditions for a counterexample. C. Hugelmeyer (arXiv:2301.01340) reduces the case of finitely many bad points to a conjecture on paths in complex vector spaces.

**Known cases in this graph.**
- locally monotone curves: `op-squarepeg-locally-monotone`;
- Liouville regular curves, which include all curves of finite length: `op-squarepeg-liouville-regular`;
- curves of positive area, by Lebesgue's density theorem (arXiv:2412.21057v5, Remark 5.5);
- an open dense set of curves: `op-squarepeg-generic-curves`;
- curves symmetric about a point or about a line: `op-squarepeg-symmetric-curves`;
- large area compared with the diameter, for finite length: `op-squarepeg-area-forces-rectangles`;
- two Lipschitz graphs: `op-squarepeg-lipschitz-graph-pairs`;
- curves whose wild part comes in similar pairs, or has a local symmetry: `op-squarepeg-paired-wild-arcs`;
- curves with finitely many wild points, each with two different tangent rays and cone cuts: `op-squarepeg-cone-cut-points`;
- curves of finite length away from finitely many points, each of these approached at an angle to the radius that has a limit, spirals of every pitch included: `op-squarepeg-limiting-angle`;
- the same with controlled coils in place of a limiting angle, the late turns having any shape given by a positive `C^1` function of the angle: `op-squarepeg-winding-arms`;
- curves with a coil whose late turns look like a closed curve with finitely many squares: `op-squarepeg-coils-of-a-shape`;
- curves of finite length with infinitely many small fingers near a self-similar point without squares, a minor case: `op-squarepeg-small-fingers`.

**What is lost for continuous curves.** Smooth curves approximating `J` carry squares, but these can shrink to a
point. Two invariants are used to stop this. The first is the number of squares mod 2, made precise in
`op-squarepeg-mod2-count-lemma`; it localises on the set where `J` is not locally monotone, and it can really be
lost. The second is the area swept between the corners, used by Greene and Lobb and by Asano and Ike; it
survives when the swept area converges uniformly along the approximation (Liouville regular curves). The two work together: a curve of finite length can lose an odd number of squares, but only at action `0`,
and it keeps others (`op-squarepeg-odd-loss-is-repaid`). A page with a picture: `notes/op-squarepeg/spiral-page.md`.

## Attempts

State of 2026-12-16. Each entry: what was tried, the step where it breaks, what would revive it. More detail in `notes/op-squarepeg/square-peg.md`.

1. **Show that squares are always lost in pairs.** Breaks at a spiral point: the double spiral of `op-squarepeg-spiral-loses-odd-count` loses exactly three, with finite length. True for germs that come in similar pairs or have a symmetry
   (`op-squarepeg-paired-wild-arcs`) and for cone cuts (`op-squarepeg-cone-cut-points`). Not to be revived as a general statement.
2. **Count with signs.** The shift of the four corners by one reverses the orientation of the space of cyclic quadruples, so a square has no sign on a closed curve. If the curve is cut at one point there are signs, but the total changes by 2 when
   a corner passes the cut, and on the spiral closed by random polygons the signed total is most often `0`. Would be revived by a canonical choice of the first corner. One candidate, not worked out: label the square so that its action, as a real number and not modulo the enclosed area, is below half
   that area; the signed count then changes only when an action crosses one half.
3. **Count in a window of actions.** Keep only squares with action between `eps` and `A - eps`, `A` the enclosed area. One expects their number to have the parity of half the rank of the Floer homology of the window; this would show directly that squares leaving at action `0` change the
   count but not the existence. Not proved: one needs the differential to be regular and symmetric under the quarter turn at the same time. It would not go further than item 4, since the squares that matter shrink with their action inside the window.
4. **Bound from below the size of a square whose action is well inside `(0, A)`.** This would solve the problem for all curves of area zero, by the theorem of Asano and Ike (see Remarks 4.2 and 5.7 of arXiv:2412.21057v5). Breaks for curves whose swept areas do not converge: a square of
   diameter `h` can have any action if the arcs between its corners wind about `1/h^2` times. For coils that become round the action itself then produces squares (`op-squarepeg-tight-coils`).
5. **The same for coils whose turns do not become round.** Take a rectangle with three corners on chosen turns and rotate it. The change of its action is, up to sign, half the integral of `(distance of the fourth corner)^2 - (radius of its turn)^2` against the angle of the fourth corner.
   First tried with large rectangles, with corners all round the coil: for turns that are not round the family can turn back, and the sign says nothing. Revived by *small* rectangles, whose corners lie on neighbouring turns at almost the same angle: then all four corners move forward, whatever the shape of the turns. Done for all coils
   given by a radius `R(theta)` with bounded, uniformly continuous `R'/R` (`op-squarepeg-infinite-coils`): infinite length forces rectangles of every shape. So shapes with a fourfold symmetry are no exception. It breaks where neighbouring turns are not nearly parallel at the scale of their distance: slopes that are unbounded or
   oscillate faster and faster, and arms that turn back round the point. To go on one needs a family of rectangles that survives without a common direction of the turns, for instance as a connected set found by a degree argument in place of a contraction.
6. **A counterexample: close the spiral of item 1 without cyclic squares.** The number of cyclic squares is even, so zero is not excluded by parity. Several hundred searches (random closing polygons with up to eleven vertices, about ten spirals, random descent on the number of squares, later also on the distance of
   two squares of opposite sign, and closings with arms of unequal length) ended with 4, 6, 8 or more cyclic squares, once with 2, never with 0. Floating point, evidence only. For finite length zero cyclic squares would need crossed ones
   (`op-squarepeg-odd-loss-is-repaid`). Such a search cannot produce a counterexample to the root claim, since these curves have finite length. A candidate must have an arm of infinite length that is not a controlled coil in the sense of `op-squarepeg-winding-arms` (it comes arbitrarily close to the radial direction, or turns back round the point, or has infinitely many corners, or changes direction faster and faster), or infinitely many points without a neighbourhood of finite length.
7. **Infinite wild sets.** Only the paired case was treated. Nothing else was tried.
8. **Arms that turn back round the point, with a degree argument.** Finitely many turnings back per arm are nothing new: after the last one the arm is an ordinary coil, and `op-squarepeg-winding-arms` looks only at a neighbourhood of the bad point. One turning back at constant speed already gives a square near the turning circle (notes), and V. Jandhyala's Theorem 1.13 (https://doi.org/10.5281/zenodo.25166552, unrefereed) covers arms that cross each small circle once, reversals included, if the turning is bounded by a power. With laps that close in on the turning circle fast enough a local count of squares can vanish. In a simplified model (thin bands, in which a square
   is four strands at one angle with heights `y0 + y2 = y1 + y3`; heuristic, not proved for curves) a hairpin that joins two opposite coils carries no square if the coil closes in on its limit circle fast enough. Such an arc exists: O. Paloviita, *A non-regular arc with no inscribed square* (https://doi.org/10.5281/zenodo.24785004, unrefereed, computer-assisted). So no
   argument that looks only at one finger can work. Undoing the fingers was tried next: without them the curve has finite length and a square. This settles fingers that are small enough, and arms that turn back round the point at scales that shrink fast enough, but for a trivial reason: a square survives every change that is small and misses its corners (remark in `notes/op-squarepeg/square-peg.md`; slightly more
   in `op-squarepeg-small-fingers`). It says nothing when the changes near the point hit every square of the curve built so far, and a counterexample must be of that kind. A square can also join two scales: two nearly touching pieces of laps, a crossing further out and a winding inside force one (`op-squarepeg-two-scales`), so in a counterexample, where the conditions of that lemma hold, everything that winds inside tight laps is smaller than their distance, up to a constant. **Where it stops.** Every finite stage has a square with action well inside `(0, A)`. A counterexample must hit all squares of each stage by later changes nearer to the point, and the new squares must again be hit, with sizes tending to `0`.
   We know no quantity that would have to grow or fall along the stages and forbid this, and no curve that does it. To be revived by such a quantity, or by a curve whose finite stages have squares only near the point.
9. **The theorem on four closed curves in a cylinder.** It asks for no common direction of the turns: four simple closed polygons in a cylinder `(R/Z) x R`, each going round once in the positive direction, with areas `A_1 - A_2 + A_3 - A_4 = 0`, jointly inscribe a square, possibly degenerate to a point (L. Valerio, arXiv:2610.21076v2, Theorem 1.2; Tao's Conjecture 5.6,
   also proved by A. Naseri Sadr according to that paper). In a thin ring the laps of an arm are almost such curves. Tried on the smallest arm that turns back once, in a flat ring. **It breaks at the first step: a lap of the arm is not closed.** If the heights of the laps fall fast enough, the arm away from its turning piece has no square, so however the laps are closed, a square given by the theorem that is not a point has a corner on a closing piece (proof in the notes).
   To be revived by a version for arcs with a hypothesis on the ends. O. Paloviita reports, without details, that no way was found to use it for planar curves (https://doi.org/10.5281/zenodo.24785073, Section 4.11).
