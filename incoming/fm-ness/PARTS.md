# The Loch Ness monster surface: a subgroup of index 2 in its mapping class group

*Drafts, 16 December 2026. The state of the build is at the end. Until somebody else has read the final statement, nothing here is a
claim.*

**Question.** Chandran, Patel and Vlamis, "Infinite-type surfaces and mapping class groups: open problems", Question 2.4: "Does the
mapping class group of the Loch Ness monster surface have any proper finite-index subgroups? Does the abelianization have any torsion?"

**What the last file says.** `MainCover.lean`: `∃ K : Subgroup MappingClassGroup, K.index = 2`. The surface is the set of all `(z, w)`
in `ℂ × ℂ` with `w² = sin (π z)`, and `MappingClassGroup` is the group of its **orientation-preserving** homeomorphisms up to isotopy.
This answers the first sentence of the question. **It says nothing about torsion in the abelianization; that sentence stays open.**
The theorem has no hypothesis: every step down to Mathlib is meant to be proved in these files.

**What Lean does not prove.** `Surface.lean` proves that this set is a connected surface. That it has one end and infinite genus, and is
therefore the Loch Ness monster surface by the classification of surfaces, is explained in words only.

**Idea.** Take away the point `p = (0, 0)`. The half-plane covers the rest of the surface, and the group of the covering is free. For every
`n` there is a circle on the surface, and the images of the `n`-th circle under all homeomorphisms that fix `p` cross each other or are
equal. So they form a system with projections (Bestvina, Bromberg, Fujiwara and Sisto, arXiv:1711.08722, section 4), one for every `n`.
Counting modulo two in these systems, with twists about infinitely many disjoint circles, gives a homomorphism onto a group of order 2.
Moving `p` along the surface carries the result over from the homeomorphisms that fix `p` to all of them.

## Files, all in `GroupApproximation/LochNess/`

| Part | Files |
|---|---|
| The surface, its homeomorphisms and isotopies | `Surface`, `Winding`, `Circles`, `Products`, `PointPush`, `Isotopy` |
| The group of the covering, as Moebius maps of the half-plane | `PingPong`, `Moebius`, `EvenWords`, `EvenFree`, `EvenHom`, `Discrete`, `FreeAction` |
| The covering of the surface without `p` | `HalfPlane/Turn`, `Fold`, `Lifting`, `Cover`, `Glue`, `Punctured`, `Peripheral` |
| Lines in the half-plane and how they cross | `Strip`, `Ends`, `Nested`, `Axis`, `AxisLevels`, `AxisChart`, `AxisLine`, `SurfaceLines` |
| The circles and the bridges; two circles of one level cross or are equal | `Inner`, `InnerGroup`, `Malnormal`, `BridgeSides`, `Hopf`, `Cocompact`, `Genus`, `HalfPlane/Classes`, `HalfPlane/Crossing` |
| Twists and their lifts | `Annulus`, `Turn`, `LiftTwist`, `TwistCount`, `TwistLift`, `LineTwist`, `HalfPlane/TwistClasses`, `Moved` |
| Infinitely many disjoint twists at once | `Bands`, `Escape`, `Rings`, `LevelsCover` |
| Projection systems and counting modulo two | `ProjectionStrong`, `ProjectionParity` |
| Crossing and twist numbers by 2 × 2 matrices | `Interlace`, `InterlaceFrame`, `InterlaceSystem`, `InterlaceEnds`, `InterlaceParabolic`, `InterlaceLines` |
| The end of the proof | `CircleFamily`, `MainCover` |

`Turn` (a full turn in a ring) and `HalfPlane/Turn` (half turns of the half-plane) are two different files.

The files belong to the lanes fm-ness, ref-counting, op-bigmaps and fm-ness-lift. Changes go to fm-ness, which builds all of them together.

## State

All 59 files compile (build of 16 December 2026, evening, warnings count as errors): no `sorry`, no axiom of our own, no raised limit.
`#print axioms mappingClassGroup_exists_index_two` gives `propext`, `Classical.choice`, `Quot.sound`, the three standard axioms of Lean.

Still to be done before the files move to their place in the library:

* a build of exactly this folder on top of main (since the first build only comments in `HalfPlane/Turn`, `Fold` and `Glue` have changed);
* somebody who has not written any of the files compares the final statement and its definitions with the printed question;
* a second search for earlier answers to the question.
