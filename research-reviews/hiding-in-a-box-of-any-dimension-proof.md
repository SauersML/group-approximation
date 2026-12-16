VERDICT: correct
REVIEWER: hide-ref-3
PROVER: op-frankl

The verdict is about the claim page, the proof page and the picture as they stand after all repairs. The readings below are kept as they were written, newest first; every repair they ask for is done.

## Fourth reading

I read the whole claim page once more. Both sentences named under "Third reading" now carry the condition ω(E) < 1: done and right, both of them. The proof page and the picture have not changed since the second reading. Nothing is left to repair.

## Third reading: two more changed sentences

1. After the theorem: "whether more than seven can hide in a shape that contains the centre of the box is open". **To repair.** As it stands this is not open: the whole box [0,2]^3 has (F), contains the centre, and |E|/ω(E) = 8/1 = 8. Open is only the case ω(E) < 1, as the first question under "Open" says. Suggested text: "whether more than seven can hide in a shape that contains the centre of the box is open for ω(E) < 1 (of the whole box a window sees only 1/8)."
2. "Who can use this": "the other case is open, see below". **To repair, for the same reason.** This was my own suggestion, and I overlooked the full box. Suggested text: "if it does contain the centre, this is open for ω(E) < 1, see below."
3. First open question, the plane case: right. It agrees with the statement of two-m-minus-one-parts-hide-in-a-square; for d = 2 we have N = 2m-1, and for m = 2 there is only one inner lattice point, so the condition on neighbours is empty and half-window-sees-a-third remains. I did not check the proof of that page.
4. "The eighth lump of part 4 hangs on a thread in the middle of the room": right.

## Second reading

I read the changed places again, by hand.

To repair:
1. The numbers 2m and 1/(2m): done. The page now has 2m+1 and (1 - s/k²)/(2m+1), and says that the gain starts at m = 3. The added sentence for m = 2 is right: s < k²/2 means ω(E) < 1/2, and then ω(E) >= |E|/3 by half-window-sees-a-third.
2. The sentence on three dimensions: done as I had asked. It now says only that lines alone are not enough, gives 1/7 for objects that miss the centre, and calls the other case open. The condition ω(E) < 1 was still missing there; it was added later, see "Third reading" and "Fourth reading".

Optional:
1. K connected: done. K is the set |u_1 + ... + u_d| + ‖u‖/2 <= ρ/2, because this inequality already gives ‖u‖ <= ρ; the left side is a convex function, so K is convex, and (b) uses this correctly.
2. Case (c): done. "At least d-1 coordinates" includes x = y, and the sentence on s0 is right.
3. Part 4 with m = 2 at the start: done.
4. Text in the picture: done, in the svg and in the image.
5. A reason for "no better bound": done, and right.

The arXiv number of the paper by Frosini and Nivat is still not checked by me.

# First reading

I read the claim page in its present form, the proof page, the picture and its svg source, the cited background claims, and the proof of part 3 of hiding-from-a-unit-window. Everything was checked by hand; nothing was computed by a program.

## To repair (both done, see above)

1. **"Who can use this", the numbers 2m and 1/(2m).** The page says that for a thin object the bound "is about 2m times the largest reading", and calls it "a guarantee" that the best window "shows at least about 1/(2m)" of it. What is proved is 2m+1 and (1 - s/k²)/(2m+1). For m = 3 that is 1/7, not 1/6, and whether 1/(2m) is true is not known: the right number lies between 2m-1 and 2m+1. Also, for m = 2 the bound (2m+1)s = 5s is weaker than the trivial 4s, so the gain starts at m = 3. Suggested text: "If s is much smaller than k², this is about 2m+1 times the largest reading, which is better than m² times for m >= 3. Read the other way round, it is a guarantee for sampling: the best position of the window shows at least the part (1 - s/k²)/(2m+1) of the object." For m = 2 one can cite half-window-sees-a-third: at least a third if s < k²/2.

2. **"Who can use this", the sentence on three dimensions.** "In three dimensions such a guarantee needs the assumption on plane sections" is not proved. Part 4 shows that lines alone are not enough; it does not show that this particular assumption is needed. The sentence also suggests that with plane sections there is a guarantee. For m = 2 that is proved only if the shape does not contain the centre; for small shapes that contain it, nothing better than 1/8 is proved, and this is the first open question of the same page. Suggested text: "In three dimensions an assumption on lines alone gives no such guarantee: by part 4 it does not improve the trivial 1/8 for m = 2. With the assumption on plane sections, part 1 gives 1/7 if the object does not contain the centre of the box; the other case is open, see below."

## The rest of the new text is right

- *Translation.* Cells of side 1/k turn the n x n matrix into [0,m]^2 and a k x k window into a unit window; s ones are the area s/k².
- *Whole-number positions.* Between two neighbouring whole-number positions the area seen is linear in each of the two shifts, so the largest value is reached at a corner, a whole-number position. So ω(E) = s/k².
- *Polyomino.* The union of the closed cells is compact and connected. A line inside a row or column meets it in an interval by convexity. On a grid line between two rows that both contain cells, the two intervals have a column in common, because the polyomino is connected through edges and must cross this line somewhere; so their union is an interval. The same holds for columns. So (C) and (L) hold.
- *The bound.* (1 - ω)|E| <= (2m+1)ω becomes at most (2m+1)s/(1 - s/k²) ones, for s < k². The proof of part 3 on the cited page is right.
- *"Up to m²s ones, and no better bound follows from s and m alone."* True: m² disjoint windows give the bound, and if one k x k block with s ones is repeated m² times, every window sees exactly s. The page gives no reason; half a line would help.
- *Picture as first line.* The description is right.
- *Open, first question.* The missing case for m = 2 is stated correctly, and what is said about the search agrees with half-window-sees-a-third.
- *Source.* The description of the rectangular scan agrees with what I remember of that paper. I did not look it up, and the arXiv number is not checked.

## The proof page and the theorem

**Section 1.** Lemma 1: if the flat already fixes the coordinate i, a slice x_i = t is the whole set or empty, so the step still works; intervals of length 0 are fine; for J = ∅ and a flat that fixes nothing or everything the statement is (F) itself or trivial. The set is compact, so "not connected" does mean two disjoint non-empty compact parts. Lemma 2: the closed intervals stay strictly on the prescribed sides of c, and for k = d the statement is that E contains c.

**Section 2.** Lemma 3, d = 1: with one of the two sets empty, both empty, A = B+s, and A > B+s (overlap), the bound holds each time. Induction step: the sets Y^x_σ' are countable unions of compact sets (cut at b >= x+1/n, then project), and so is the set of all pairs (a',x) with a' in Y^x, so Fubini applies in both orders. For fixed a' the signs σ' are united first and then the case d = 1 is used, as the text says. Tests for d = 2, m = 2, s = 1:
- all signs ++ on the unit square: |M| = 1 = |Y|;
- signs -- below the diagonal a_1+a_2 = 1 and ++ above it: |M| = 1/2 + 1/2 = |Y|; exchanged: |M| = 2;
- signs -+ on the left half and +- on the right half: |M| = 1 = |Y|;
- signs -- on the left half and +- on the right half: |M| = 1 = |Y|.

With m = 3, signs -- on [1,2]^2 and ++ on [0,1]^2 the parts overlap, and |M| = 7 >= 2.

**Section 3.** Part 1: the unit cubes z - (1,...,1) + [0,1]^d lie in [0,m-1]^d and overlap only in volume 0, and O(a,σ(z)) lies in the empty orthant at z. For d = 2, m = 3 I tried several choices of signs at the four inner points; each time at least 4 cells were empty, and exactly 4 occurs. For d = 3, m = 2 one cell is empty and 7 remain. Part 3: the sets Y_σ are closed, cover [0,m-s]^d, and E misses all of M; the limit s -> r is right, also for ω(E) = 0. The example with x_j <= θ has (F) for every kind of flat. No window lies in it, and the largest value is attained, so ω(E) < 1.

**Section 4.** Lemma 4 is right.

**Section 5.** The number of points is m^d - (m-1)^d. A function f as described exists: the values are finitely many, 0 belongs to z = h, the others are at most -1/(d-1), and small pieces of slope 1 can be joined by steep pieces. The points differ by at least 1 in some coordinate. E is S together with the lumps, because on ‖u‖ = ρ the lump lies on S. (F): the path that lowers |F| works for every free coordinate, also the last one, and also in flats that pass a lump beside its centre; ‖u‖ stays below ρ on the way. If the section of E is not empty, the section of S is not empty. No inner lattice point is in E.

**Section 6.** The order h, then f and r, then the η_j, then ρ is consistent: the properties of f stay true for a smaller r. Test for d = 3: h = 0.2, r = 0.01, zeros at 0.04, 0.12, 0.2 for the values -2, -1/2, 0, η = (0.004, 0, -0.004), ρ = 0.0005. Then s0 = (0.204, 0.2, 0.196), the thread ends in (1.234, 1.23, 1.226), and p* = (1.2345, 1.2305, 1.225). All coordinates in the last lump are at least 1.224 > 1.21 = 1+h+r and below 2, and |η_j - η_l| >= 0.004 > 0.002 = 2(d-1)ρ. So all conditions hold together. Cases (a), (b), (c) were checked one by one, including lines through s0 and through the end of the thread, and the thread beside the lumps with two coordinates 1+h. The 2^d points differ by at least 1 in some coordinate. As it must be by part 1, this shape does not have (F): a plane that cuts the thread meets it in a point apart from the rest.

**Title, theorem, picture.** Each of the four parts is proved. The title is right: 1/8 by part 4, seven by part 2, "never more unless the shape contains the centre" by part 1. The formula 4√ω - ω is part 3 for d = m = 2. The remarks on related work are marked as seen in excerpts only; the number of cells in a largest weak antichain is N, as one sees from the diagonals. The picture shows seven lumps at the right cells and the eighth on a diagonal thread; every two of them differ by at least 1 in a coordinate, so the sentence about the window is true also for the drawing.

## Optional remarks (not needed for correctness; all done, see above)

1. Section 6, "It is compact and connected": this uses that K is connected, which is not said. K is even convex, since it is the set |u_1 + ... + u_d| + ‖u‖/2 <= ρ/2. That also gives the first half of (b) at once.
2. Section 6 (c): "agree in all coordinates but one" should be "agree in at least d-1 coordinates", so that x = y is included; the argument covers it. One could add: s0 is in E0, so in the exceptional case g meets E in the same set as E0.
3. Claim, part 4: "(L) alone gives nothing for d >= 3" is proved for m = 2, as the rest of the sentence says, and m >= 3 is listed as open. "For d >= 3 and m = 2, (L) alone gives nothing" would be clearer.
4. Picture, "Allowed only if lines are checked, but not planes": this is true for the thread in the drawing. Whether an eighth part can hide in some other way in a shape with (F) through the centre is the first open question. "This thread is allowed only if ..." would exclude a wrong reading.

## The first open question, d = 3, m = 2: a short try, no counterexample

This part was done roughly, with estimates and not with proofs, and has no influence on the verdict. I looked for eight small equal lumps, any two at least 1 apart in some coordinate, on a thin shape with (F) through the centre.
- A staircase (0,1), (1,1), (1,0), (2,0) in a plane, times an interval. The eight points are exactly far enough apart, but there is no room for lumps in a box of side exactly 2: between the lumps on the two sides of the middle, Lemma 2 forces a slab that is much larger than a lump.
- The pinwheel, in the plane: lumps near (1,0), (2,1), (1,2), (0,1). Lemma 2 fills the arms up to the centre, and the ratio drops to about 2.
- A family in space with lumps near (1,0,0), (2,1,b), (c,1,0), (e,f,1), (c+1,2,1), (e+1,1,b+1), (0,f+1,1), (1,2,2). For the box-shaped lumps that I tried, Lemma 2 forces a box around the centre with at least 8 times the volume of a lump.
- A family with a threefold symmetry: (w,w,w), (1+w,0,1), (1,1+w,0), (0,1,1+w), (2,1,v), (v,2,1), (1,v,2), (1+v,1+v,1+v) with v = 1-w and w <= 1/2. The eight points alone force no volume. But as soon as they are thickened to boxes, the forced parts are, by a rough estimate, at least of the order of the lumps.

So the obstacle each time is the volume that Lemma 2 forces near the centre. This is no proof that 7 is right; other shapes of lumps, and shapes that are not small, were not examined.
