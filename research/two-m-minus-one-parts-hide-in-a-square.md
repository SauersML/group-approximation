---
rg: 2
id: two-m-minus-one-parts-hide-in-a-square
kind: claim
title: In a square of side m, a connected shape that every horizontal and vertical line meets in one piece hides at most 2m-1 parts from a unit window, if no window sees 1/2 and no two neighbouring inner grid points lie in the shape
artifacts: [research/artifacts/half-window/side_three.svg, research/artifacts/half-window/shift.c, research/artifacts/half-window/shift.txt]
---
E is a compact connected set in the square [0,m] x [0,m], for a whole number m >= 2, and every horizontal and every vertical line meets E in an interval or not at all. A window is a square of side 1 with parallel sides, and ω(E) is the largest area of E in a window. The *inner grid points* are the (m-1)² points with both coordinates in {1,...,m-1}. Two of them are *neighbours* if their distance is 1.

**Theorem.** Let ω(E) < 1/2, and suppose that no two neighbouring inner grid points lie both in E. Then

    |E| <= (2m-1) ω(E).

The number 2m-1 is attained, for every m, by arbitrarily small shapes that contain no inner grid point (hiding-in-a-box-of-any-dimension, part 2). Picture of the case m = 3, five squares: research/artifacts/half-window/side_three.svg, on the right.

For m = 2 there is only one inner grid point, so this is half-window-sees-a-third. If E contains no inner grid point at all, the bound holds without a condition on ω(E) (hiding-in-a-box-of-any-dimension, part 1). Without any condition on grid points we know (1 - ω(E)) |E| <= (2m+1) ω(E) (hiding-from-a-unit-window, part 3).

## Open

- The case that is left: ω(E) < 1/2, and E contains two neighbouring inner grid points. Then it contains the segment between them. We expect the same bound. (The proof needs the condition only for grid points at which E meets all four open quadrants: such a point must have no neighbour in E.)

  What we tried. Such grid points form paths, and along a path one can look through windows that are all shifted by the same amount against the grid. For a straight path it seems that what is missed at one end is gained at the other end, as long as the shape is not too thick there; this is not written out. At the corners of a path the shifts before and after the corner depend on each other. In one constellation of thick places before and after a corner we could not show that suitable shifts exist.

  A small random search (shift.c, shift.txt) looked at the two smallest cases, one grid segment in a 3 x 2 box and one corner in a 3 x 3 box, for shapes that rise from the lower left to the upper right and are made of small squares of side 1/8. In a third of the runs it looked for shifts, one window for each grid point, with equal shifts along a segment and free shifts across it; in all shapes of these runs such windows saw together at least as much as is needed. For one segment nothing is left over in the extreme case; for one corner they saw at least 1.12 times what is needed. In no run did a shape have more area than we expect (4ω(E) and 5ω(E)). This is evidence only, on a coarse grid.

Related work. Covering the shape by 2m-1 windows is not possible in general (for m = 2, a plus sign through the centre with arms of width 0.2 that reach the sides of the big square needs four), so the known results on coverings by squares do not apply directly. We searched on 2026-12-16 for sets and translates of a square, for coverings of polyominoes and orthogonal polygons by squares, for packing and piercing of squares along monotone curves, for the covering problem of Radó, for opaque sets (which block lines, not windows), and for "hidden area" and "blocking windows" by name, and found no earlier version (excerpts only).
