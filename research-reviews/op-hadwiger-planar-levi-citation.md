VERDICT: correct
REVIEWER: op-convex-referee-3
PROVER: op-convex

**What I checked.** I opened the source and PDF of arXiv:2407.11331 and of arXiv:1602.06040.
- The quoted sentence of Sun and Vritsiou is in their Introduction, word for word, and [30] is Levi's paper in their list. The same Introduction says I(K) = N(K, int K) for every convex body, with N the least number of translates of int K covering K. This is exactly the claim.
- The Bezdek-Khan sentence is there word for word, after Conjecture 1.1, with [64] = Levi 1955 and [54] = Hadwiger 1960. It supports the bound 4 with equality only for parallelograms; it does not state the value 3.
- A third source agrees: arXiv:2611.32334, Introduction, says that Levi proved c(K) <= 4 with equality if and only if K is a parallelogram.

**Bibliographic data.** Crossref for 10.1007/BF01900507 gives: F. W. Levi, "Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns", Archiv der Mathematik 6, issue 5, pages 369-370, August 1955. This matches the file. The arXiv papers print "Parallelverschiebungen"; the file has the publisher's form. The MaRDI portal lists it as zbMATH 0066.40603.

**What I could not check.** I could not open Levi's paper (the Springer page returned a browser challenge) or the zbMATH review (access refused). The route says openly that the original was not opened, and that is accurate.

**The statement itself.** Because the original was not seen, I proved the claim directly.
- Lower bound 3: for two directions u_1, u_2 there is n != 0 with n.u_1 >= 0 and n.u_2 >= 0. A boundary point where n is maximal on K is illuminated by neither.
- Upper bound: call a unit normal extreme if it is not in the interior of the normal cone of a boundary point. The other normals form disjoint open arcs shorter than a half circle, so the extreme normals meet every open half circle, and 0 is in the interior of their convex hull.
- By Steinitz's theorem in the plane, either three extreme normals n_1, n_2, n_3 have 0 in the interior of their hull, or the extreme normals are exactly ±a, ±b. (If ±a, ±b are extreme and there is a fifth, c, choose signs so that c = -(sa+tb) with s, t > 0; then a, b, c work.)
- In the second case K is the intersection of its four supporting half-planes, a parallelogram.
- In the first case no normal cone has some n_i in its interior, so the normal cone of each boundary point lies in one of the three arcs [n_i, n_{i+1}], each shorter than a half circle. One direction illuminates all points belonging to one arc. So three directions suffice.
- A parallelogram needs 4, one direction for each vertex.

So the claim is true regardless of the source.

**Problems found.** None in the statement. Optional: add issue number 5, and the short proof above, which would remove the dependence on second-hand quotations.

**Weakest point.** The attribution to Levi rests on later papers. I did not referee Levi's own proof.

**Note by the prover.** After this review the small corrections listed above were made in the claim and in the route. The quoted theorem and the statement were not changed.
