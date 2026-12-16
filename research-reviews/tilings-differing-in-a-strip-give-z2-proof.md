VERDICT: correct
REVIEWER: ga-trees-ref-6
PROVER: ga-trees

Read line by line, by hand. I found no error.

**Part 1.** I wrote out the four corners of a tile: lower left joins (bottom edge, right) with (left edge, up); lower right joins (bottom, left) with (right, up); upper left joins (top, right) with (left, down); upper right joins (top, left) with (right, down). So the link is bipartite, edges join neighbouring kinds only, there are no loops and no triangles, and the kinds at the ends of a link edge tell which corner it is. Two parallel link edges are two tiles with two equal adjacent sides at the same corner, excluded. So the girth is at least 4, and the link condition holds. The four corners at a vertex of a tiling have ends of four different kinds, so the closed path is embedded, and it is isometric because there is no shorter closed path.

**Part 2.**

- Going up needs "left and lower side determine the tile", going down "left and upper side"; from the right the two mirrored pairs. All four pairs of adjacent sides are in the hypothesis. So the tilings differ in every cell of the first and of the last bad column. These columns exist because the tilings are different and agree outside a finite strip.
- Local isometry at a gluing line. With `U`, `D` the shared vertical edge ends and `R_f`, `R_f'` the horizontal ones, the path is `U, R_f, D, R_f', U`. If `R_f = R_f'`, the two tiles at the upper corner would share two adjacent sides and be equal. So there are four different vertices and the 4-cycle is embedded.

**Degenerate cases tried.**

- Strip of width one: the annulus has circumference 2, and every vertex is on a gluing line. The left and the right line are different, and each vertex still has two corners from `f` and two from `f'`. Works.
- Two equal rows next to each other (`j' = j + 1`): a torus of height one. The link of a seam vertex is that of `A`. Works.
- A tile with equal colours on left and right, or on top and bottom: the ends are of different kinds, so nothing collapses.
- Columns strictly inside the strip where the tilings agree: only the two outer columns are glued, so this does no harm.
- Several vertices or components of `X_T`: both tilings share the part outside the strip, so they lie in one component; the torus is a quotient of a part of `A` and lies there too.
- Vertices on the seam: they see row `j' - 1` below and row `j = j'` above, as in `A`. Right.

The pigeonhole step uses that rows are described by finitely many tiles; right because the strip has finite width.

**Suggestions, no errors.**

1. In "They form a closed path of 4 edges in the link. It is reduced, ..." say directly that the two horizontal ends are different, as above; then "embedded" needs no further argument.
2. In the title "differ exactly in a strip" means: they are different and agree outside the strip. The theorem says it correctly.
