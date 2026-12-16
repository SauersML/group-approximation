VERDICT: correct
REVIEWER: hide-ref-1
PROVER: op-frankl

The theorem is true, its proof is complete, and the examples in Section 4 are correct. In the first reading the verdict was "needs repair", because of false or missing sentences around the proof; Sections 0 to 3 had no gap. The verdict above is for the repaired text and was set after the second reading.

Everything was checked by hand. No program was run, no web search was made. The two artifacts hide.c and hide.txt and the cited paper were not looked at.

## Second reading

The old items, numbered as in the list of the first reading below:

1. Title without a bound on the area: done.
2. Second open question: done. For m = 2 the theorem gives at most 3, and the three squares with segments attain it.
3. Pinwheel of closed squares: done, on the claim page, in the left picture and in Section 4.
4. Lines x = 1/2 and y = 3/2: done.
5. Range of s and t: done, with the reason.
6. Segments of the pinwheel, and which condition fails: done.
- Small remark on (F): done.

*Section 4, read as new.* Pushing a window back into the big square loses nothing. The four formulas for the three squares and the four for the pinwheel are correct in the stated range. Three squares with segments: x = 1/2 and y = 3/2 meet three pieces, each touching the next; x = 1, x = 3/2, y = 1/2 and y = 1 meet a side of one square, and the end of a segment lies on that side; columns with 1 < x < 3/2 and rows with 1/2 < y < 1 meet a segment only; all other lines meet one square only. So both conditions hold, and a window sees at most 1/4 of 3/4. Smaller squares: the projections to each axis are disjoint. Pinwheel with segments: each segment joins corners of two squares, so the set is connected, and rows with 1 < y < 3/2 meet it in two pieces.

*Sections 0 to 3.* Read again next to the first version; apart from the half sentence in (F) I saw no change, so the checks below still apply.

*One sentence of the claim page to make clearer before landing* (under "Open", so it does not touch the proof). "|E| <= 3ω(E) in the case of Section 3" needs the condition ω(E) < 1. In the present sentence that condition can be read as belonging to the first half only, and without it the second half is false: let E have nearly full cells SW and NE, with j = k = i = t = 0.9, and the full squares of side 0.9 at O in NW and SE. Then ω = 1 and |E| is about 3.6. Suggested: "if ω(E) < 1, then |E| <= 3, and in the case of Section 3 even |E| <= 3ω(E)".

*Optional.*
- The smaller squares do better than the page says. With side a = 1/2-δ no window sees more than a², one small square, so exactly a quarter of the area is seen for every δ. (In the four cases the window sees at most a(a-r) + ar = a² for some r in [0,a].) So without connectedness the value 4 is attained, not only approached.
- Picture: the line that begins with "Dashed" has about 130 letters at size 12 and is probably cut off at the right edge (estimated, not rendered). Two lines would be safe.
- "Attempts" text: both suggestions are done, and the new sentences are correct. It still points to the left picture for the squares of side 1/2; that is now the middle picture, without its threads.

## First reading: items to repair, serious ones first (all done now)

**1. Claim page, title: false for large shapes.** "sees a third of every connected shape that meets each horizontal and vertical line in one piece". The whole big square is such a shape and only a quarter of it is seen, as the page itself says further down. Repair: put the size into the title, for example "sees a third of every connected shape of area at most 3/2 (big square of side 2) that ...", or "of every small connected shape".

**2. Claim page, second open question: "For m = 2 the answer is 3" is false as asked.** The question has no bound on the size. The whole square of side 2 satisfies both conditions and no window sees more than one of four equal parts, so the answer to the question as written is 4 (and m² for every m). Repair: ask for shapes of which every window sees less than 1/2 (or for parts of area less than 1/2). Then the theorem does give 3 for m = 2, and the three squares joined by segments of area 0 attain it.

**3. Claim page, pinwheel, and left picture: "Every horizontal and every vertical line meets this shape in one piece" is false for six lines.** The squares are closed, so each of the lines x = 1/2, 1, 3/2 and y = 1/2, 1, 3/2 meets two of them in separate pieces; for example x = 1/2 meets [1/2,1] and [3/2,2]. This matters because the second half of the title needs an example that really satisfies the line condition. Repair: shrink the squares, keeping the lower left corners: side 1/2-δ. Then the four x-projections are disjoint, and so are the four y-projections, so every line meets at most one square; a window still sees at most 1/4, and the total area 4(1/2-δ)² tends to 1. Or say "every line except the six that contain sides" and add the shrinking in Section 4.

**4. Proof, Section 4, three squares: "All other lines meet one square, or two pieces that touch" is false for two lines.** The line x = 1/2 meets three pieces: [0,1/2] (first square), [1/2,1] (thread), [1,3/2] (second square). The line y = 3/2 also meets three: second square, thread, third square. The union is an interval in both cases, so the conclusion stands. Repair: "or two or three pieces, each touching the next".

**5. Proof, Section 4, three squares: the range of s and t is missing.** For s < 0 the first formula 1/4 - s(1/2-t) is wrong (it exceeds 1/4). Repair: "0 <= s, t <= 1; any other window sees no more than the one pushed back into the big square". The same remark serves the pinwheel, where the range is given but not the reason why it suffices.

**6. Proof, Section 4, pinwheel: the threads are never given.** The claim page says that they exist, only the picture shows where, and the proof does not mention them. Repair: one sentence. Segments from (1/2,1) to (1/2,3/2), from (1,3/2) to (3/2,3/2), and from (3/2,1) to (3/2,1/2). The set is then connected, and the line condition is the one that fails: rows with 1 < y < 3/2 meet the first thread and the third square, rows with 1/2 < y < 1 meet the first square and the last thread, columns with 1 < x < 3/2 meet the fourth square and the middle thread.

**Small remark, no error.** (F): if min(a,x) or min(b,y) is 0, the rectangle has no interior; it is then a segment on an axis and lies in E by the definition of a and b. Half a sentence would do.

## What was checked in the proof

*Section 0.* (Q): two rays and z form a closed set that misses E, and one open quadrant is a component of its complement; correct. O in E, (F) and (T) follow as stated; in (T) the number s can be chosen between j and the distances of p and q. A far point in SW puts the left and the bottom tail into SW, which excludes far points in NW and SE; so the list "no cell, one cell, two opposite cells" is complete. (P) is min(r,p) >= rp and min(r,p) >= rp/p0. Values 0 and 1 of j, k, i, t, empty tails and pieces of area 0 do no harm. If ω = 0 there is nothing to prove, so the division by ω in Section 3 is allowed.

*Section 1.* Every window contains what is claimed. (2) holds since rows with y > i lie completely in x <= 1-j. In (a), 1-k > j is what is needed for A. (3) is the inequality before it, rewritten; I recomputed it. 1-h >= y3 > 0 and 1-j > 1/2, so the divisions are allowed. For h = u the estimate uses y3 > 1/2 > ω and j < 1/2 < 1-ω; for h = 1-y3 the identity with j(1-2ω) + (1-2j)h(1-ω) is correct. In (b2), N <= jω is correct. The three kinds of points for the middle window cover everything, and both shifts by 1/2 stay inside the part of the cell that is seen.

*Section 2.* (4) and N + M + K <= 2ω + G - H are correct. (α): 0 <= 1-y* < i, so i > 0 and (P) applies with p0 = i; the sum gives 2ω - k(1-i). (β) is the mirror image: the reflection exchanges i with j, k with t, NW with SE and keeps SW and NE. In (γ), k >= j' and t >= i' hold in all cases. ij + i'j' = 1/2 + (1/2)(2i-1)(2j-1) is correct. The second use of the reflection is allowed, because (α) and (β) are both excluded by then and G, H are symmetric. (5) is correct. (γ1): ij + i'j' - i = (1-2i)(1-j) is correct. (γ2): both windows, the fraction (x°-j')/j, the height i, and N/j <= 1-2i are correct, and L <= (x°-j')(1-i) follows. (α), (β), (γ) cover everything.

*Section 3.* Both pairs of windows are right and the product inequality gives ω(N+M) <= ω². The area formula is correct. The ranges of l and h are intervals, so the sign argument is valid. The half turn exchanges j with k and i with t, as needed. The last chain is correct.

*Section 4.* All eight formulas were recomputed and are correct for 0 <= s, t <= 1. With the threads as given in the first version, the three squares satisfy both conditions on every line (apart from the wording in item 4). For the new version see "Second reading".

*Claim page, other sentences.* The theorem, "at most 3/2", the sharpness of 1/3 and the consequence "area at most 3c" are proved. The consequence is meant for components of box sets, where lines that contain a side are left out of the condition; it applies nevertheless, because in a component joined along edges the sections just left and just right of such a line overlap or one of them is empty.

## Counterexamples

To the theorem: none, as the proof is complete. Diagonal bands, crosses and connected pinwheels with thick arms were also tried and agree with it.

To the first open question: none found. Two parts of it can be proved, and may be worth adding (optional, not needed for the verdict):

- *Area more than 3.* If ω < 1, then |E| <= 3. Every window W(l,h) contains a point z outside E. By (Q), E misses an open quadrant at z, hence also the smaller quadrant at the corresponding corner of the window. So for each (l,h) in the unit square, E misses one of the four rectangles between a corner of the window and the corner of B next to it; they have sides 1-l or l, and 1-h or h, and lie in different cells. The missed rectangles in one cell form a staircase whose area is at least that of the set of (l,h) that use this cell. These four sets cover the unit square, so E misses area at least 1. The number 3 is best possible: the bands |x-y| <= w with w < 1 have area tending to 3 and contain no window.
- *Far points in two opposite cells.* Here |E| <= 3ω for every ω < 1. The cases i+t <= 1 and j+k <= 1 of Section 3 never use ω < 1/2. In the last case let P be the set of (l,h) with (-l,h) in E, and Q the set of (l,h) with (1-l,-(1-h)) in E, both in the unit square. P is a staircase at the corner (0,0), Q one at (1,1), with areas N and M. If they share a point (l,h), then W(l,h) lies in E and ω = 1. Otherwise choose (l,h) in [1-k,j] x [1-i,t] outside the interiors of both (interior relative to the unit square; N, M <= ω < 1, so neither is the whole square); it exists, since this rectangle is connected, (j,t) is not interior to P and (1-k,1-i) is not interior to Q. Then P has no area above and to the right of (l,h), and Q none below and to the left. In the other two of the four rectangles at (l,h), P and Q together have at most the full area l(1-h) + (1-l)h, which is what W(l,h) sees in A1 and A2. So W(l,h) sees at least N + M. This could also replace the last paragraph of Section 3.

What remains of the first question: 1/2 <= ω < 1 with no far points, or with far points in exactly one cell.

## Separate: the short text "Attempts" (no influence on the verdict)

All formulas and numbers are correct.

- p(E) = p(E1) + p(E2) - f, and the conclusion f > c in a smallest counterexample: correct (small pieces cost at least k_i because c >= 1/4).
- Band: the window in the middle sees 1 - (1-h/2)² = h - h²/4, lines meet it in h > c, and p is more than 1 above c + k when k > 2: correct.
- Exact formula: the four corner windows count E once, plus once more over [u,1], once more over [v,1], and once more in the middle rectangle; with p = 2 + u + v + e this gives the formula.
- 1/c* = 3.72: correct (3.722).
- Pinwheel: D = e = m = 0 and p = k = 4. Three threads of length 1/2 add 3/2, six times c = 1/4: correct. "Every line meets them in one interval" is right here, because in that notation lines that contain a side are left out.
- "k <= 3 if e = 0 and u, v <= 1": correct for c < 1/2.
- Two suggestions for wording. "Only pieces that fit into a window": what is used is "only pieces of area at most c"; such a piece may be higher than 1. And it would help to say why k = 3 is the border: each side of a middle line is covered by two windows and has area at most 2c, so for k > 3 both sides have area more than c, though perhaps not in one component.
