---
rg: 2
id: billiards-with-caustics-near-the-edge-are-ellipses
kind: claim
title: "A smooth, positively curved convex billiard table whose boundary has a neighbourhood filled by a continuous family of smooth convex caustics is an ellipse (OpenAI)"
---
**ESTABLISHED (literature import)** by `billiards-with-caustics-are-ellipses-via-openai`. The theorem is due to
OpenAI, [*Rigidity of Smooth Billiards with a Continuous Caustic Collar*](https://github.com/openai/math/tree/main/preprints/Rigidity-of-Smooth-Billiards-with-a-Continuous-Caustic-Collar-September-24-2026), 24 September 2026.

**In plain words.** On an elliptic billiard table every path that once touches a certain smaller ellipse touches it again after each bounce. Such a curve inside the table is called a caustic, and in an ellipse these curves fill a whole ring along the edge. Birkhoff's question is whether only ellipses can do this. For smooth tables whose edge is curved everywhere, and a complete ring of such curves, all of them smooth,
along the edge, the answer is yes.

**Statement.** Let `D` be a bounded strictly convex domain in the plane whose boundary is a smooth simple closed curve of positive curvature. A caustic is here a smooth simple closed regular curve in `D` that bounds a strictly convex set, such that each segment of a billiard path that is tangent to it is still tangent after the reflection at either end. Suppose that a
neighbourhood `A` of the boundary in the closed domain is the image of a homeomorphism `H` from (circle) x `[0, 1)`, such that `H` maps (circle) x `{0}` onto the boundary and (circle) x `{b}` onto a caustic for each `0 < b < 1`. Then `D` is the inside of an ellipse; circles are included.

**History, as told in the paper.** The conjecture is attributed to Birkhoff; an early printed form is in work of Poritsky. Bialy proved that the table is a circle if the whole phase space, which is a cylinder, is filled by continuous invariant curves that all go around the cylinder. (In an ellipse the curves that belong to paths between the two foci do not; this is our remark.) Bialy and Mironov had the theorem for centrally symmetric tables if the caustics form a `C^1` family that reaches from the edge to the caustic of the paths that close up after four bounces. Near ellipses there are results of Avila, De Simoi and Kaloshin, of Kaloshin and
Sorrentino, and of Koval, and for nearly centrally symmetric tables of Kaloshin, Koudjinan and Zhang. Lazutkin showed that every sufficiently smooth table of positive curvature has many caustics near the edge, but with gaps between them.

**What it gives us.** No page here depends on it yet.

**Not said.** A family of caustics with gaps, even one that comes arbitrarily close to the boundary, is not enough for the theorem. A companion paper of OpenAI, *Continuous Phase Foliations Create Analytic Caustic Collars*, 24 September 2026, states the same conclusion if not the table near its edge but the space of paths near the edge is filled by a continuous family of invariant curves; we have read only its abstract. The theorem assumes nothing about the motion farther inside; but since the table must be an ellipse, the motion there is that in an ellipse too.
