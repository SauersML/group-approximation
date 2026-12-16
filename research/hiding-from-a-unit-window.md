---
rg: 2
id: hiding-from-a-unit-window
kind: claim
title: In a square of side m, m² small squares can hide from a unit window so that it never sees more than the area of one; if the shape is connected and meets each horizontal and vertical line in one piece, 2m-1 can hide, and for small shapes hardly more than 2m+1
artifacts: [research/artifacts/half-window/side_three.svg]
---
A shape E lies in a square of side m, for a whole number m >= 2. A window is a square of side 1 with parallel sides. Let |E| be the area of E and ω(E) the largest area of E in a window. The number |E|/ω(E) says into how many equal parts the shape is hidden: no window sees more than the area of one part. As m² windows cover the big square, it is at most m². The case m = 2 is half-window-sees-a-third.

We ask for two properties of a compact set E.
- (C) E is connected.
- (L) Every horizontal and every vertical line meets E in an interval or not at all.

Picture for m = 3: research/artifacts/half-window/side_three.svg

**Theorem.**
1. With (L) alone, and with (C) alone, |E|/ω(E) = m² is possible.
2. With (C) and (L), |E|/ω(E) = 2m-1 is possible, for shapes as small as one likes.
3. With (C) and (L), always (1 - ω(E)) |E| <= (2m+1) ω(E).

So each property alone changes nothing, and both together turn m² into about 2m. For 0 < ω(E) < 1 part 3 says |E|/ω(E) <= (2m+1)/(1-ω(E)). So the largest possible value of |E|/ω(E) for shapes with ω(E) <= δ tends, for δ -> 0, to a number between 2m-1 and 2m+1.

The third part says nothing useful for large shapes, and it cannot: of the whole big square, which has both properties, a window sees only the part 1/m².

## Open

- Is 2m-1 the right number for all m, for shapes of which no window sees 1/2 or more? For m = 2 it is, by half-window-sees-a-third. For every m it is if no two neighbouring inner lattice points of the big square lie in the shape, by two-m-minus-one-parts-hide-in-a-square. If none of these (m-1)² points lies in the shape, the condition on 1/2 is not needed; see hiding-in-a-box-of-any-dimension, which also treats higher dimensions. What remains is a shape that contains a segment between two neighbouring inner lattice points.

Related work. Part 3 is the usual averaging over all positions of the window together with a formula for the area of a sum of two sets. We found no earlier version of the question; see the searches listed in half-window-sees-a-third, no further search was made for this page.
