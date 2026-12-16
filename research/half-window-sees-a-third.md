---
rg: 2
id: half-window-sees-a-third
kind: claim
title: In a square of side 2, a window of side 1 sees a third of every connected shape of area at most 3/2 that meets each horizontal and vertical line in one piece; with only one of the two conditions a quarter is all one can promise
artifacts: [research/artifacts/half-window/three_shapes.svg, research/artifacts/half-window/hide.c, research/artifacts/half-window/hide.txt]
---
A shape E lies in a square of side 2. You look at it through a window, a square of side 1 with parallel sides that you may put anywhere. How much of E can you be sure to see in the best position? Four windows cover the big square, so at least a quarter of E. Can E really hide that well?

Picture: research/artifacts/half-window/three_shapes.svg

**Four squares can.** Put four squares of side 1/2 into the big square [0,2] x [0,2] like a pinwheel:

    [0,1/2] x [1/2,1],   [1/2,1] x [3/2,2],   [3/2,2] x [1,3/2],   [1,3/2] x [0,1/2].

No window sees more than 1/4, the area of one square. Make the squares a little smaller, side 1/2 - δ with the same lower left corners. Then every horizontal and every vertical line meets at most one of them, so it meets the shape in one piece; but the shape is not connected. Or keep the squares and join them by three segments: now the shape is connected and still shows only a quarter, but some lines meet it in two pieces.

**With both conditions one square has to go.** Let ω(E) be the largest area of E in a window.

**Theorem.** Let E be a compact connected set in a square of side 2 which meets every horizontal and every vertical line in an interval (or not at all). Then

    ω(E) >= min( 1/2, |E|/3 ).

So if E has area at most 3/2, some window sees at least a third of E. The number 1/3 cannot be improved: take the three squares

    [0,1/2] x [0,1/2],   [1/2,1] x [1,3/2],   [3/2,2] x [3/2,2]

and join the first two by the vertical segment from (1/2,1/2) to (1/2,1), the last two by the horizontal segment from (1,3/2) to (3/2,3/2). Both conditions hold, and no window sees more than 1/4, a third of the area.

Some bound on the area is needed, because of the whole big square only a quarter is seen.

**Where the question comes from.** It is the picture behind the step that is missing in plane-four-squares-overtake-rectangle (see "Attempts" there). It gives one part of that step: a piece that meets every line in one interval, lies in a 2 by 2 box, and shows at most c < 1/2 in every window has area at most 3c.

## Open

- Large shapes. Is ω(E) >= min(1, |E|/3) for all E as in the theorem? This would say: a window sees a third of E, or can be filled completely. The reader of the proof found two parts of the answer, both yes: if ω(E) < 1, then |E| <= 3, and in the case of Section 3 of the proof even |E| <= 3ω(E). The arguments are in the review file, and nobody else has checked them. What remains is 1/2 <= ω(E) < 1 in the cases of Sections 1 and 2. In all cases with ω(E) < 1 one has |E| <= 4√ω(E) - ω(E), by hiding-in-a-box-of-any-dimension; for ω(E) near 1 this is close to 3. A small random search (hide.c, hide.txt, sets made of 12 columns, 18 seconds) found no counterexample. This is weak evidence, because in the range in question the search ended in sets that contain a whole window. For ω(E) < 1/2 it came to |E|/ω(E) = 2.99999 and never above 3.
- A window of side 1 in a square of side m. How large can |E|/ω(E) be for a shape with both conditions of which no window sees 1/2 or more? For m = 2 the answer is 3; without connectedness it is 4 = m². For general m see hiding-from-a-unit-window: between 2m-1 and about 2m+1 for small shapes, and m² with only one of the two conditions. For higher dimensions see hiding-in-a-box-of-any-dimension.

Related work. The four-quadrant lemma used at the start of the proof is well known for polyominoes in discrete tomography; a form of it is Lemma 1 in https://arxiv.org/abs/2012.08332 (seen as an excerpt). We found no earlier version of the theorem. Searched on 2026-12-16: the open web, for orthogonally convex sets and hv-convex polyominoes together with square windows, translates of a square, density and discrepancy; results were read as excerpts only.
