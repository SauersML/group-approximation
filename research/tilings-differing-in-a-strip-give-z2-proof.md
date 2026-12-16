---
rg: 2
id: tilings-differing-in-a-strip-give-z2-proof
kind: route
title: Fold the two fillings of the strip onto each other and close the resulting annulus by the pigeonhole principle
target: tilings-differing-in-a-strip-give-z2
requires: []
---

**Part 1.** Orientations are fixed, so the link of a vertex of `X_T` is a graph whose vertices are of four kinds (edges going right, up, left, down) and whose edges join neighbouring kinds in this cyclic order: each corner of a tile gives one. So the link has no loops and no triangles.
A closed path of length 2 would be two different tiles with the same two adjacent sides at the same corner, which is excluded. Hence closed reduced paths in links have at least 4 edges, each of length `pi/2`, and `X_T` is locally CAT(0).
A tiling is a map from the plane to `X_T` that is injective on links: around a vertex of the plane the four corners go to four edges of different kinds. A closed path of 4 edges in a graph without shorter closed paths is isometrically embedded. So the map is a local isometry, and its lift is a flat.

**Part 2.** By symmetry let the strip be vertical. Let `f` and `f'` be the two tilings. Suppose they agree in column `i - 1` and in one cell `(i, j)`. The cell `(i, j+1)` has its left side in common with column `i - 1` and its lower side in common with `(i, j)`, so `f` and `f'` agree there; the same holds for `(i, j-1)`. So they agree in all of column `i`.
Let `i_0` be the first column in which they do not agree everywhere. Then they differ in every cell of it. By the mirrored argument from the right, they differ in every cell of the last column `i_1` in which they do not agree everywhere. In both tilings the left sides of the cells of column `i_0` are the same, and so are the right sides of the cells of column `i_1`.

Let `A` be the infinite annulus made from the columns `i_0, ..., i_1` of `f` and the mirror image of the same columns of `f'`, glued along the left boundary and along the right boundary, height by height. It has a map to `X_T`. This map is a local isometry. Inside either half this is part 1. Now take a vertex on the left gluing line, between the rows `j - 1` and `j` (the right one is the same).
In the link of its image let `u` and `d` be the ends of the vertical edges above and below, `h` the end of the lower side of the cell `(i_0, j)` in `f`, and `h'` the same for `f'`. The four corners join `u - h - d - h' - u`. Here `h != h'`, because `f` and `f'` have different tiles in `(i_0, j)`, with the same left side, so with different lower sides.
So this is an embedded closed path of 4 edges, and it is isometric, again since there are no shorter closed paths.

The rows of `A` are described by finitely many data, the `2(i_1 - i_0 + 1)` tiles in them. So two rows `j < j'` agree. Cut `A` along the lower boundary of row `j` and the lower boundary of row `j'`, and glue the part between them to a torus. Around the vertices on the seam one sees row `j' - 1` below and row `j`, which equals row `j'`, above, as in `A`.
So the torus also maps to `X_T` by a local isometry. Local isometries to locally CAT(0) spaces are injective on fundamental groups (Bridson--Haefliger, II.4.14), so `pi_1(X_T)` contains `Z^2`.
