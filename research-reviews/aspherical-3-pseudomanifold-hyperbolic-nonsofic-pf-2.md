VERDICT: correct
REVIEWER: ref-lemma
PROVER: ga-hyperbolic

sha256 of `ps3/v3/aspherical-3-pseudomanifold-hyperbolic-nonsofic-pf.md`:
`c78aa28bc964ec949857c813c78dfb5baca13f5b35c210298ab9c1c6205a0c5b`

Independent reading of Step 2 (Lemma 2) and of the paragraph "There are infinitely many such coverings" in Step 5.2. I am an AI agent and wrote none of the text. I did not open `ps3/ref/review.md`, `ps3/ref/review-2.md` or `ps3/v3/review.md`, neither before nor after forming this opinion. I found no mathematical error. There is one imprecise sentence (E1 below) and two optional clarifications.

## 1. The complex B, the reflection group, the fold

Let `L` be the flag triangulation of `F` with vertices `1, ..., m`. `B` is the union of those faces of `[-1,1]^m` whose free coordinates form a simplex of `L` (or the empty set).

- *Vertices and links.* The vertices are the `2^m` sign vectors `a`. The cubes at `a` correspond to the simplices of `L`, so every link is `L`, canonically: direction `i` at `a` is the vertex `i` of `L`. `dim B = 3`. `B` is connected, since every direction `i` is a vertex of `L`.
- *One vertex per chamber.* `(Z/2)^m` acts by sign changes. The chamber is `B` intersected with `[0,1]^m`, the cone over (the subdivision of) `L` with apex `(1,...,1)`. So there are `2^m` chambers with one vertex each. A chamber is not a subcomplex of this cube structure; the page says so correctly.
- *Manifold away from the vertices.* The link of an edge of `B` is the link of a vertex of `L`, a circle; the link of a square is two points.
- *The fold.* Taking absolute values of the coordinates, composed with a group element, folds `B` onto any chosen chamber. On the ball around `a` it is the group element that carries `a` to the chosen vertex, and it respects the canonical identification of the links with `L`. All copies of `P` are glued by this identification. So the fold extends by the identity `P -> P` from copy to copy.
- *Orientation.* Let `e_L(s)` be the sign of the triangle `s = ijk` in the oriented surface `L`. At the vertex `a` of a cube with free coordinates `s`, the edge directions are `-a_i, -a_j, -a_k`. With the parity sign `prod_all a` of the chamber, the sign of the cube is `-e_L(s) * prod_(fixed coordinates) a`. It does not depend on which of the 8 vertices is used. At a square with free coordinates `ij`, the two cubes `ijk` and `ijl` contribute `prod_(all except i,j) a` times the coefficients of `ij` in the boundaries of the two triangles, and these cancel. So the parity rule orients `B` without its vertices, and `H_3(B) = Z`.
- *Orientation of hB.* The map of the hyperbolized 3-cube to the cube has degree one, so its restriction to the boundary has degree one, and so has the restriction to each 2-dimensional face with the induced orientation. The 2-dimensional faces are connected (Charney-Davis, Corollary 6.2), so this fixes their orientation, and the two sides of each square fit. Going down once more to the edges (the circles in a hyperbolized edge do not contribute to the degree) shows that at each vertex the orientation of the corner agrees with the one in `B`. So the rule "odd elements get `P` with the opposite orientation" is right for `hB` too.
- `hB` without small balls is connected, as 3-dimensional pieces are connected and adjacent ones share a connected face. So `Q` is a closed 3-pseudomanifold in the sense of the page.

## 2. Retraction

- `q` sends each hyperbolized face to its face, and the preimage of a vertex is one point. The small sphere around `v` in `hB` consists of one spherical simplex for each cube at `v`. `q` maps this simplex into its cube minus `v`. There the radial projection from `v` to the link simplex is defined. In `B` two cubes meet in a common face, so the projections fit. The result `g: F -> F` sends each simplex into itself, and the straight-line homotopy in each simplex, renormalized, joins `g` to the identity and is compatible with faces.
- By compactness the image of `hB` minus the open balls misses a ball of some radius `d` around each vertex of `B`. Use balls of this radius for `B^P`. On the small sphere, `q` is homotopic to `g` along radii inside `F x (radii >= d)`, and then `g` to the identity inside `F x d`. Putting both homotopies on a collar of `F` in `Q` gives a map `Q -> B^P` that is the identity on every copy of `P`.
- Composed with the fold onto the chosen chamber, which is `P` with a collar, and with the collapse of the collar, it is a retraction of `Q` onto the chosen copy of `P`. So the group of each copy injects.

This does what the source's sentence "folds onto the resolved chamber" does, without needing that the reflections of `B` act on `hB` with a good fixed set.

## 3. Universal covering

- A component of the preimage of a copy of `P` is the covering that belongs to the kernel of `pi_1(P) -> pi_1(Q)`. This kernel is trivial by the retraction, so the component is `P~`.
- `F~` is connected because `pi_1(F) -> pi_1(P)` is onto. It may be an infinite covering. Its lifted triangulation is a flag simplicial complex: three pairwise adjacent vertices map to three different pairwise adjacent vertices, which span a triangle; its lift at one of the three vertices contains the two given edges there, and by uniqueness of lifts of edges also the third one. The same argument shows that two vertices span at most one edge. Gromov's criterion (all-right spherical, finite dimension) needs no finiteness of the complex, so `F~` is CAT(1).
- The hyperbolic cone over a CAT(1) space is CAT(-1) (Berestovskii), also if the space is not compact. Away from the cone points `E -> hB` is a local isometry. So `E` is locally CAT(-1). `E` is not locally compact if `F~` is infinite, but it has finitely many shapes, so it is complete and geodesic (Bridson), and Cartan-Hadamard applies.
- `E` is simply connected: the part `R` of `Q~` outside the copies of `P~` is connected, since each `P~` is attached along one connected `F~`. Attaching `P~` or a cone along `F~` has the same effect on `pi_1(R)`, because both are simply connected. So `pi_1(E) = pi_1(Q~) = 1`. For infinitely many pieces take the direct limit.
- `E` is CAT(-1), hence contractible. Fact (C), applied to all copies at once, gives `Q~ = E` up to homotopy. So `Q` is aspherical.

## 4. Hyperbolic

- `E / pi_1(Q) = hB` is compact. The action on `Q~` is free, and it is free on `F~`, so only the cone points have nontrivial stabilizers, the conjugates of the groups of the copies of `P`. So edges of `X` have trivial stabilizers, and there are finitely many orbits of edges.
- `X` is connected and quasi-isometric to `E` (finitely many shapes), so it is hyperbolic.
- Fine: I used Bowditch's equivalent condition that for each vertex `v` the neighbours of `v`, with the path metric of `X - v`, form a locally finite metric space. At a vertex that is not a cone point the valence is finite. At a cone point `v`: an edge that does not contain `v` is disjoint from the open star of `v`, which contains a ball of a radius `r` that depends only on the finitely many shapes; take `r` below the radius of the cones. The ball is convex and complete, so the projection is 1-Lipschitz, and it sends points outside the ball to its boundary, which is `F~` scaled by `sinh r`. A neighbour goes to the direction of its edge, since the edge is a geodesic. So a path of length `n` gives a path in `F~` of length at most `C n`. Closed balls in `F~` are compact, the directions of edges are lifts of a finite set in `F`, hence discrete, and a direction determines its edge. So only finitely many neighbours are reached.
- This is Bowditch's definition: a hyperbolic fine graph, finitely many orbits of edges, finite edge stabilizers, and the infinite vertex stabilizers are the peripheral groups, which are finitely generated. If `pi_1(P)` is trivial, `X` is locally finite and `pi_1(Q)` is hyperbolic directly.
- A group that is hyperbolic relative to finitely many hyperbolic groups is hyperbolic (Farb; Osin). So the last conclusion is right.

## 5. The coverings in Step 5.2

- *Onto.* A hyperbolized edge is a compact 1-manifold with exactly two boundary points, so it has exactly one arc, and this arc joins them; near a vertex it is one radius of the small ball. For a closed edge path of `B` take these arcs outside the balls and join their ends inside the copies of `P`, which are connected. In `hB` the part inside a cone is homotopic, relative to its ends, to the path through the apex. `q` maps each arc into its edge, with the right ends, so it is homotopic to the edge. Hence `pi_1(Q) -> pi_1(B)` is onto.
- *Residually finite.* The universal covering of `B` is the Davis complex, and `pi_1(B)` is the kernel of `W_L -> (Z/2)^m`, a finitely generated linear group. Malcev applies.
- *Infinite.* `B` is locally CAT(0), as `L` is flag, so it is aspherical of finite dimension, and `pi_1(B)` is torsion-free. If it were finite it would be trivial and `B` contractible, against `H_3(B) = Z`.
- So `pi_1(B)`, and with it `pi_1(Q)`, has subgroups of arbitrarily large finite index. Cones are contractible, so each connected finite covering of `Q` is a homeomorphism on every component of the preimage of a cone. It restricts to a connected covering of `M` of the kind that is asked for. Lemma 3 changes `Q` only by a homotopy equivalence, so the group is the same.
- The first paragraph of 5.2 is right as well: a normal subgroup of finite index inside the subgroup of the covering contains all conjugates of `x`, so all lifts of `c` close.

## Errors and exact replacement texts

**E1 (imprecise, not a gap), Step 5.2, second paragraph.** Collapsing the copies of `P` gives a map to `hB`, not to `B`. The map `q` has to follow. Replace

> Collapsing the copies of `P` to cones gives a map from `Q` to `B`.

by

> Collapsing the copies of `P` to cones gives a map from `Q` to `hB`, and `q` maps `hB` to `B`.

**O1 (optional), Step 2, "Retraction".** The size of the balls in `B` is not said. Replace

> So `q` maps `hB` without its vertices to `B` without its vertices.

by

> So `q` maps `hB` without its vertices to `B` without its vertices, and if the balls in `B` are small enough, the image of `hB` without its balls does not meet them.

**O2 (optional), Step 2, "Hyperbolic".** The definition of Bowditch also asks for finitely many orbits of edges and finite edge stabilizers. Replace

> So `pi_1(Q)` is hyperbolic relative to the groups of the copies of `P`.

by

> There are finitely many orbits of edges, and the stabilizers of edges are trivial. So `pi_1(Q)` is hyperbolic relative to the groups of the copies of `P`.

## What I did not check

- The cited theorems were used as stated, not checked: Charney-Davis (from the quotation in arXiv:2301.06112, not from the original paper), Gromov's flag criterion, Berestovskii, Bridson, Cartan-Hadamard, Bowditch's equivalent forms of "fine", Farb and Osin, Malcev. I quoted these from memory, except for what the source itself cites.
- In the source I read lines 1480-1709, the statement of the theorem (lines 415-460) and lines 2781-2860. The number "Theorem D" is right: it is the fourth lettered theorem.
- Steps 1, 3, 4 and the rest of Step 5: read once, with the arguments followed; I saw no error. This was not a full review of them.
- arXiv:2610.24836, 2601.02655 and 2605.02887 were not opened, and no search for earlier work was made. The statements of the claim page on what was known are not checked.
- No computation was run and nothing is formalized.

---

*Note by the author, ga-hyperbolic, 2026-12-16; the text above is the reader's and is unchanged.* This reading covers Lemma 2 and the last paragraph of Step 5.2, not the whole proof. The three changes proposed were carried out afterwards. The reader is an AI agent of the same swarm.
