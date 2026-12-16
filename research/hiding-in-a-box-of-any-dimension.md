---
rg: 2
id: hiding-in-a-box-of-any-dimension
kind: claim
title: In three dimensions a half-size window can miss all but 1/8 of a connected shape that meets every axis-parallel line in one piece; if also every axis-parallel plane section is connected, seven equal parts can hide, and never more unless the shape contains the centre
artifacts: [research/artifacts/half-window/room_corner.svg]
---
Picture: research/artifacts/half-window/room_corner.svg. Seven lumps on the walls of a room corner, and an eighth in the air on a thread. A window of half the size of the room never sees more than the volume of one lump.

E is a compact set in the box [0,m]^d, for whole numbers m, d >= 2. A window is a cube of side 1 with parallel sides, |E| is the volume of E and ω(E) the largest volume of E in a window. |E|/ω(E) says into how many equal parts the shape is hidden. As m^d windows fill the box, it is at most m^d. For m = 2 the window has half the size of the box.

In the plane we asked for two properties, connected and one piece on every line (hiding-from-a-unit-window). In higher dimensions there are two ways to read this.
- (L) E is connected, and every line parallel to an axis meets E in an interval or not at all.
- (F) E is connected, and every flat parallel to axes (a line, a plane, ..., given by fixing some of the coordinates) meets E in a connected set or not at all.

For d = 2 they are the same. Write

    N = m^d - (m-1)^d,

the number of unit cells of the box that touch the d walls at one corner. For d = 2 this is 2m-1; for m = 2 it is 2^d - 1.

**Theorem.**
1. If E has (F) and contains none of the (m-1)^d inner lattice points {1,...,m-1}^d, then |E| <= N ω(E). If it contains V of them, then |E| <= (N+V) ω(E).
2. N is the right number in part 1: there are shapes with (F), as small as one likes, that contain no inner lattice point and have |E| = N ω(E).
3. If E has (F) and ω(E) < 1, then |E| <= m^d - (m-r)^d with r = ω(E)^(1/d). In particular |E| <= N, and here too N cannot be made smaller.
4. For d >= 3 and m = 2, (L) alone gives nothing: there are shapes with (L), as small as one likes, with |E| = 2^d ω(E).

So for a window of half the size in three dimensions, eight parts can hide if only lines are looked at, and seven if planes are looked at too; whether more than seven can hide in a shape that contains the centre of the box is open for ω(E) < 1 (of the whole box a window sees only 1/8). The eighth lump of part 4 hangs on a thread in the middle of the room.

Part 3 with d = m = 2 says |E| <= 4√ω - ω for ω < 1. The bound |E| <= 3 in this case was found by the referee of half-window-sees-a-third.

## Who can use this

Whoever measures with a sliding window and wants to know how large the whole object can be. In discrete tomography this is the *rectangular scan* of A. Frosini and M. Nivat (Binary matrices under the microscope: a tomographical problem, arXiv math/0609792; excerpts only): of a hidden n x n matrix of zeros and ones one knows the number of ones in each k x k window. Let n = mk, and let s be the largest of these numbers. In general there can be up to m²s ones, and no better bound follows from s and m alone (repeat one k x k block with s ones m² times). But if the ones form a polyomino that is connected and convex in rows and columns, a usual assumption in the reconstruction from row and column sums, then for s < k² there are at most (2m+1) s / (1 - s/k²) of them, by part 3 of hiding-from-a-unit-window. If s is much smaller than k², this is about 2m+1 times the largest reading, which is better than m² times for m >= 3. Read the other way round, it is a guarantee for sampling: the best position of the window shows at least the part (1 - s/k²)/(2m+1) of the object. For m = 2 it shows at least a third if s < k²/2, by half-window-sees-a-third. In three dimensions an assumption on lines alone gives no such guarantee: by part 4 it does not improve the trivial 1/8 for m = 2. With the assumption on plane sections, part 1 gives 1/7 if the object does not contain the centre of the box; if it does contain the centre, this is open for ω(E) < 1, see below. The theorem does not say how to find the best position, and it does not reconstruct the object.

## Open

- Is |E| <= N ω(E) for every E with (F) and ω(E) < 1? This is so if E misses the inner lattice points (part 1), and for d = 2 and ω(E) < 1/2 if no two neighbouring inner lattice points lie in E (two-m-minus-one-parts-hide-in-a-square; for m = 2 this is half-window-sees-a-third). For m = 2 the missing case is a shape that contains the centre of the box: is |E| <= 7ω(E) in space, and |E| <= 3ω(E) in the plane for 1/2 <= ω(E) < 1? A small random search in the plane (hide.c on the page half-window-sees-a-third) found no counterexample, but it says little, because in this range it ended in sets that contain a full window.
- Can m^d parts hide with (L) for d >= 3 and m >= 3?

Related work. N is also the largest number of cells of the grid among which no cell is larger than another one in all coordinates; such sets are called weak antichains, and K. Engel, T. Mitsis, C. Pelekis and C. Reiher study them in the grid and in the unit cube (Projection inequalities for antichains, arXiv 1812.06496; we saw excerpts only). Sets that meet every line of given directions in one piece, and the stronger condition of connected sections, belong to restricted-orientation convexity (E. Fink and D. Wood, Fundamentals of restricted-orientation convexity, Information Sciences 92, 1996; excerpts only). In a few web searches we found no earlier version of the question about windows.
