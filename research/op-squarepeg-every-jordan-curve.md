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
Zenodo (O. Paloviita, for example https://doi.org/10.5281/zenodo.24785018) lists many necessary conditions for a counterexample.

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
- curves with a coil whose late turns look like a closed curve with finitely many squares: `op-squarepeg-coils-of-a-shape`.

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
   For round turns that angle increases, so the sign of the integrand decides. For other shapes the family of rectangles can turn back, and the sign says nothing. Done for turns that approach a fixed shape with finitely many squares (`op-squarepeg-coils-of-a-shape`). For shapes with a family of squares that turns round with the shape it would be revived by a family of rectangles in which the fourth corner always moves
   forward; the case that looks hardest is a shape with a fourfold symmetry that is not a circle.
6. **A counterexample: close the spiral of item 1 without cyclic squares.** The number of cyclic squares is even, so zero is not excluded by parity. Several hundred searches (random closing polygons with up to eleven vertices, about ten spirals, random descent on the number of squares, later also on the distance of
   two squares of opposite sign, and closings with arms of unequal length) ended with 4, 6, 8 or more cyclic squares, once with 2, never with 0. Floating point, evidence only. For finite length zero cyclic squares would need crossed ones
   (`op-squarepeg-odd-loss-is-repaid`). Such a search cannot produce a counterexample to the root claim, since these curves have finite length. A candidate must have an arm of infinite length whose angle to the radius does not settle, or infinitely many points without a neighbourhood of finite length.
7. **Infinite wild sets.** Only the paired case was treated. Nothing else was tried.
