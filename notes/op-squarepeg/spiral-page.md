# A curve of finite length that swallows an odd number of squares

![A polygonal spiral, cut at three depths, with three squares hanging on each cut](spiral.svg)

**The problem.** Does every closed curve in the plane that does not cross itself contain the four corners of a square? Toeplitz asked this in 1911. For
smooth curves the answer is yes, and the classical reason is a count: a smooth curve has an *odd* number of squares whose corners come along the curve in their order round the square
(here called cyclic squares, counted with multiplicity). An odd number is not zero.

**The obvious plan for all curves.** Approximate the curve by smooth curves or polygons. Each of them has an odd number of squares. In the limit some squares may shrink to a point and disappear. If they always
disappeared in pairs, an odd number would remain, and the problem would be solved.

**The picture shows that they do not.** Take the spiral through the points `1, mu, mu^2, ...` with `mu = 1 + 5i/12`, joined by segments, and a second arm, the first one turned by `nu = (-4 + 3i)/5`. The two arms
meet at the centre, and the total length near the centre is finite. Cut the centre off with a short chord (red). Exactly three cyclic squares hang on the chord. Cut deeper: the same three squares, smaller. In the limit all three are gone, and the
spiral has no cyclic square of its own. Three is odd. So every closed curve that ends in this spiral keeps an *even* number of cyclic squares, and the count alone cannot exclude zero.

This is a theorem, checked in exact arithmetic; the proof was checked by a second AI agent and is not peer reviewed: `op-squarepeg-spiral-loses-odd-count`. What is lost depends only on the shape of the curve at the bad point: `op-squarepeg-local-index-of-wild-set`.

**What the spiral does not swallow.** To each square on a curve belongs a second number, its *action*: the area swept along the curve from the first corner to the second and from the third to the fourth, the corners counted round the square, taken modulo the area `A` inside the curve and up to sign. For the three lost
squares, with the distance from the centre to the ends of the chord as unit of length, it is `-0.025`, `-0.232`, `-0.456`, and it is multiplied by `(12/13)^2 = 0.852` with every step of the cut. So the three leave at the action `0`. The theorem of Asano and Ike
gives a square whose action lies strictly between `0` and `A`. It cannot leave with them. So there remain two cyclic squares, or one of even multiplicity, or a square whose corners do not come in order: `op-squarepeg-odd-loss-is-repaid`.

**When the action can fail too.** A square can shrink with an action away from `0` only if the areas swept along the approximating curves do not converge, as for an arm that winds round the point so often that it sweeps infinite area. The simplest such arms are coils that meet the radius at an angle tending to a right angle,
like `r = 1/sqrt(theta)`. For them the same action, followed along a rotating rectangle with three corners on the coil, gives squares on the coil itself, in every neighbourhood of its centre: `op-squarepeg-tight-coils` (known before, in an unrefereed paper of V. Jandhyala, https://doi.org/10.5281/zenodo.25166552; the proof here is a different, short one). With this

> A closed curve that has finite length away from finitely many points, and approaches each of these at an angle to the radius that has a limit, contains a square: `op-squarepeg-limiting-angle`.

Coils whose late turns look like some other closed curve, not a circle, are easier when that curve has only finitely many squares: these squares survive on the coil (`op-squarepeg-coils-of-a-shape`).

![A coil whose turns have four petals, with six squares on it, one further in than the other](coil.svg)

**Coils of any shape.** The turns need not be round. Take a coil whose late turns look like a flower with four petals: each turn is close to a curve that has a whole family of squares turning round with it, and this looked like the place where a curve without a square could hide. It cannot. Slide a small square along the coil with three corners on three neighbouring turns. If the coil
had no square, the fourth corner would stay between the same two turns as long as the chosen turns are close together, and during that time the action of the square would be constant up to the area of one turn. But turns that begin to crowd together, and then stay close or separate again, do not allow that. So

> A coil whose direction changes at a controlled rate and stays away from the radial direction has finite length or contains a square, and rectangles of every shape: `op-squarepeg-infinite-coils`. A closed curve that has finite length away from finitely many points, with such coils or arms of finite length at these points, contains a square: `op-squarepeg-winding-arms`.

Large parts of the first statement were known before, from unrefereed preprints: for coils that are a fixed flower shrinking slowly, and for many that leave wide gaps now and then (V. Jandhyala, Corollary 1.11 and Theorem 1.6; O. Paloviita for squares). We have not seen the general statement in print. The proof was checked by a second AI agent and is not peer reviewed.

**Fingers.** One can also spoil the areas away from the centre. Take the polygonal spiral of the first picture; it contains no square at all, in whatever order one takes the corners (`op-squarepeg-odd-spiral-has-no-square`, exact computation). Attach to it, nearer and nearer to the centre, small fingers that run round a tiny circle and come back, the later ones so many more times that the areas they sweep do not tend to zero. Now the count fails and the areas fail, at the same point. Still

> A curve of finite length with infinitely many such fingers near a point without squares contains a square, however often the fingers wind, if they are small enough: `op-squarepeg-small-fingers`.

The reason is short. Undo all fingers but finitely many. The curve then has finite length, so it has a square, by the theorem of Asano and Ike. If the whole curve had none, this square would have a corner where a finger was undone and another on a finger that was kept, and small fingers are too far apart for that. Both proofs were checked by a second AI agent and are not peer reviewed.

**What is left.** Arms of infinite length that turn back round the point itself again and again, come arbitrarily close to the radial direction, have infinitely many corners, or change direction faster and faster; and curves with infinitely many bad points. In general the question is open for these. Special cases are known: finite `p`-variation with `p < 2` (Asano and Ike, arXiv:2609.11598), and arms that cross each small circle once, with a bound for the turning (V. Jandhyala, Theorem 1.13, unrefereed).

*Figures:* `research/artifacts/op-squarepeg/draw_spiral.py` and `draw_coil.py` in the same folder; the squares on the coil are computed in floating point, with corners on the coil up to `1e-15`. *Attempts and dead ends:* section Attempts of `op-squarepeg-every-jordan-curve`, and `square-peg.md` in this folder.
