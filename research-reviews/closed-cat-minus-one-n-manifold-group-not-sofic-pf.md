VERDICT: correct
REVIEWER: ref-golden
PROVER: ga-hyperbolic

The verdict above is for the repaired text in `v2/`. Everything from here to "Searched" is the first review, of the first version, whose verdict was "gap"; see "Second look" at the end.

## In short

For `n >= 4` I found no error. Theorem 1 for `n >= 4` and Theorem 2 are proved, given the older route and the preprint of Sandhu and Thom.

The verdict is "gap" because of one sentence of the claim, the one about `n = 3`. As written it is not proved, and it is false for some `K`. The proof itself says the right thing there. With the replacement text in change 1 my verdict is "correct"; if that text is used as it stands, no further reading by me is needed. Changes 2 to 7 are wording.

## The error (change 1, necessary)

Claim, after Theorem 1: "For `n = 3` the same holds with a closed 3-pseudomanifold in the place of a manifold, without 3."

"The same" includes property 1, and property 1 says that all links are PL spheres. For `n = 3` the link of `P` at a vertex `w` of `K` is a surface `S_w` that contains `Lk(w)`. If `Lk(w)` is not planar, this cannot be a sphere. For the complex of Sandhu and Thom not all links can be spheres: `P` would be a closed 3-manifold, whose group is residually finite, but it contains a group that is not sofic. Section 4 of the proof has it right ("For `n = 3` they are 2-spheres or the surfaces `S_w`").

Replace the sentence by:

> For `n = 3` there is a closed 3-pseudomanifold `P` with a piecewise hyperbolic metric of curvature `<= -1` that has property 2. Its link at a vertex of `K` is a connected closed orientable surface that contains the link in `K`, so in general it is not a sphere; at every other point the link is a 2-sphere or one of these surfaces again.

## What I checked, and how

I read the claim, the new proof, both older routes in full with their claims, and the whole source of the preprint (Sections 2 to 4 in detail). "Derived" means that I did the step again by hand. "Program" means `ref_check.py` in this folder.

**0, universal cover.** Derived. At an inner point of an edge the two directions along the edge have distance `pi`, since the edge lies in a triangle; so edges are geodesics, and edges with the same ends are equal. Two triangles with the same vertices give a double edge in a link, so they are equal. Loops are excluded by the colors. So `K~` is a simplicial complex, locally finite, with the links of `K`. An element of `G` that preserves a simplex fixes its vertices, so it is 1.

**1, the form.** Derived, and by program in exact arithmetic. The determinant is `4 - 4 phi = -2.47`, its conjugate is `6.47`; the minors `4 - phi^2 = 3 - phi` are `1.38` and, conjugated, `3.62`; the third is 4. So the signatures are `(2,1)` and `(3,0)`, and the angles at `w_0, w_1, w_2` are `pi/2, pi/5, pi/5`.

**1, the norm argument.** Derived. `|x - t| <= 4` and `|sigma(x - t)| <= 4`, so the norm is at most 16, and a nonzero element of `rO` has norm at least `r^2 >= 25`. The program lists all `x` in `Z[phi]` with both absolute values at most 2: for `r = 5, 6, 7` none is congruent to a different `t`; for `r = 2, 3, 4` there are exceptions, so a lower bound on `r` is needed, and the text has one.

**1, (a) to (d).** Derived. (a) from `x = t = 2`; (b') from `x = -phi` or `0`, with `pi - pi/p_k` for the other side of a wall; (c) from the negative determinant; general position from the positive minors; (d) by the choice of `r`, which does not see the angles. Discreteness, cocompactness, no torsion, and the passage from `C` to `X` do not use the ring or the angles. All this holds for `n = 3` too.

**2, Lemma 2 with 4-cycles.** Derived for `n >= 4` and `n = 3`.

- Adjacent `u, u'`: a common vertex other than `u, u'` and those of `S_t` would be a common neighbour, so a 3-cycle; the links are bipartite.
- Not adjacent: `B_e` and `B_e'` meet exactly in the common neighbours, and no two of these are adjacent in either ball. The smaller ball of `e` is the set where the coordinate of `u` is at least that of every `u_i`, so it does not contain them. So the smaller balls are disjoint, also when three or more balls share a vertex.
- The boundary of `W_w` is full, `Lk(w)` is full, and the link of `w` in `J~` is `S_w`. None of this uses 4-cycles. Three vertices of `K~` that are pairwise adjacent without spanning a triangle do no harm.
- For `n = 3` the links of the vertices of `W_w` and the orientation by the two colors in `Lk(w)` are as in the older route.
- Program: `W_w` for the links `K_(2,2)`, `K_(3,3)`, `K_(2,5)` and the graph of the cube, for `n = 3` and `n = 4`. All intersections are as claimed; all vertex links are spheres (for vertices of `K`) or balls; the boundary and the graph are full; the Euler characteristic is that of the graph.

**2, equivariance.** Derived. Choose `S_t` first, then `S_e`, then `S_w`, one for each orbit. Stabilizers of simplices are trivial and colors are preserved, so the orientations can be carried along as well. Every simplex of `K~` lies in finitely many simplices of `J~`.

**3, slit surfaces.** Derived. With 20 triangles at a vertex the colors of the neighbours alternate. If the next vertex of the path has the color of the previous one, the split is even: 10 and 10. If not, it is odd: 9 and 11. Both leave at least 5 on either side, so the angles are at least `pi/2` and a path with at most three edges has no repeated vertex.

**3, the quotient.** Derived; this was the point I looked at most. In each of the four cases there is a vertex `w` in the smallest simplex of all flags of the orbit: Case 1 any vertex of `tau`; Cases 2, 3 and 4 the vertex named there. If `c` and `gc` are in one orbit, then `w` and `gw` are both the vertex of that color in `g tau`, so `gw = w` and `g = 1`. So the orbits map bijectively, no involution gets a fixed point, and links are unchanged. The argument uses only which simplices occur in an orbit, not the metric, so it is not circular. `Ch` is finite, so `P` is compact.

**4, the four cases, both angles.** Derived. `theta >= pi/p_k >= pi/5` for both angles in (b'), as `p_k` is between 2 and 5. Case 1: `20 theta`. Case 2: two half-discs with at least 5 triangles each; the vertex has the color `c(i)`, which can be any color, and `pi/5` is enough. Case 3: arcs of length at least `pi`. Case 4: the color of `w` is `k`, so the bound `2 p_k` on cycles belongs to the same `k` as `theta`. Condition (2) is right, also for `p_k = 2`: then the path has at most one edge, and it would be a second edge from `p` to `p'`. Lemma 3 does not depend on the angles.

**5, Step 6.** Derived. `K~` is embedded in the space made from `Ch~`, and the embedding commutes with `G`. So two points of `K~` become equal in `P` only if they are in one orbit of `G`, and the image is `K`, with all its multiple edges. The angle at the vertices of `D` is `pi/p_k`, so the metric is that of `K`. Local convexity at vertices, at inner points of edges and of triangles is as before.

**5, Steps 7 and 8.** I read them again for hidden use of the angles, of 16 triangles, or of `K` simplicial, and found none. Step 7 also uses that no point lies on faces of all three types `e_i` (Lemma 1 (c)), which holds. I took over the quoted theorems (Armstrong, Kirby and Siebenmann, Davis and Januszkiewicz) without opening them.

**6, Theorem 2.** Checked against the source. The three sides of the face `L A R^(-1)` join three different vertices. The side lengths are those of `D` with `pi/2` at `O`. The link at `O` is simple and bipartite. The links at `V` and `W` have an immersion to `Gamma`, which is simple with girth at least 10; so they have no double edges and no cycle with fewer than 10 edges. Every `L`- and `R`-edge lies in a face because the map from `J(x)` to the product is a bijection; every `A`-edge does because a line keeps at least `q - 1` points. (The preprint speaks of "edges contained in no face"; there are none.) Lemma 4.1 and Theorem A have these numbers in the source.

**The other places of the older proof.** Every use of `pi/4`, `3 pi/4`, 8 edges, 16 triangles, "at least 4 triangles" and "`K` simplicial" is covered, with one harmless exception, change 4.

**The rest of the claim.** The sentence on Riemannian metrics in "What is not claimed" agrees with the page it cites, since `pi_1(P)` contains the group of `K`. I read that page but not its proof.

## Changes 2 to 7 (wording)

2. Proof, 4, second sentence. "An edge of `R_T(c)` has the length `theta`" is not true for the edges of length `pi/2`. Replace "An edge of `R_T(c)` has the length `theta >= pi/p_k >= pi/5`." by:

   > In each simplex of `R_T(c)` the edge between the vertices of the types `e_i` and `e_j` has the length `theta >= pi/p_k >= pi/5`; all other edges have the length `pi/2`.

3. Proof, 2, second bullet. The vertex `u` itself is not mentioned. After "But the common vertices are the common neighbours of `u` and `u'` in `Lk(w)`:" insert:

   > `u` is not in `B_e'` and `u'` is not in `B_e`, as they are not adjacent, and

4. Proof, 2, last paragraph. The older text derives "a simplex of `S_w` meets `G_0` in the empty set, a vertex or an edge" from the bound of 8 edges. After "The link `S_w` contains `Lk(w)` as a full subcomplex." insert:

   > As `Lk(w)` is a graph, a simplex of `S_w` meets it in the empty set, a vertex or an edge.

5. Proof, 5. Replace "*Steps 7 and 8* use only that `P` is a finite complex `(X x Ch)/~` in which all links are PL spheres and CAT(1). They do not change." by:

   > *Steps 7 and 8* are for `n >= 4`. They use only that `P` is a finite complex `(X x Ch)/~` in which all links are PL spheres and CAT(1), and that no point of `X` lies on faces of all three types `e_i`. They do not change.

6. Proof, 6. Theorem A only says that some complex exists. Replace "The group of `K` is not sofic by their Theorem A" by:

   > The group of `K` is not sofic, by the proof of their Theorem A, which is about this complex

7. Claim, "Status". `STATUS_LINE` is still a placeholder.

## What I did not do

- I did not check the older routes line by line as a new referee; I checked the places that this proof changes or uses.
- I did not check that the group of Sandhu and Thom is not sofic, as told.
- I did not test the pattern of chambers, or its quotient by `G`, with a program. That part rests on the argument above.
- No human expert has read this review.

## Searched

Two web searches on 2026-12-16, of which I saw excerpts only: closed aspherical manifolds with locally CAT(-1) piecewise hyperbolic metrics and groups that are not sofic; and hyperbolic groups that are not sofic inside groups of closed negatively curved manifolds. No result states Theorem 2, and none mentions soficity. This is weak evidence. The nearest texts are about the geometric side:

- J.-F. Lafont and L. Ruffoni, [Special cubulation of strict hyperbolization](https://people.math.osu.edu/lafont.1/SCSH.pdf)
- [Homology growth, hyperbolization, and fibering](https://arxiv.org/html/2301.06112v2)
- I. Belegradek, [Aspherical manifolds with relatively hyperbolic fundamental groups](https://arxiv.org/pdf/math/0509490)
- [Incubulable hyperbolic 3-pseudomanifold groups](https://arxiv.org/html/2601.02655v2)

## Second look (2026-12-16)

**First verdict:** "gap". The claim said that for `n = 3` "the same holds" with a 3-pseudomanifold, and this included that all links are PL spheres. That was not proved, and it is false for some `K`. For `n >= 4` I had found no error.

**What I read again.** I compared both files in `v2/` with the versions I had reviewed, line by line with a program (`ref_diff.py`), and read every line that differs. I did not read the unchanged lines a second time.

- All seven changes are made, with my texts and at the right places. Nothing else is changed, except that the sentence "Searched" now also counts my two searches, which is right.
- The new sentence on `n = 3` is what Sections 4 and 5 of the proof show.
- The Status paragraph says correctly what I did, what my program tested, and that the pattern of the chambers was not tested by program.

**Verdict now:** "correct", for Theorem 1 (with the part on `n = 3`) and for Theorem 2, given the older routes and the preprint of Sandhu and Thom. The limits in "What I did not do" still hold.
