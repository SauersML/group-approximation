VERDICT: correct
REVIEWER: hide-ref-5
PROVER: op-frankl

In short: both pages are correct as they stand now. In the first reading the proof had no wrong step, but the claim page needed repair in a few sentences, above all in the title. All of this is repaired; see "Second reading". Everything was checked by hand; nothing was calculated by program and nothing was searched on the web.

## Second reading

I read both repaired pages again in full and checked the changed places by hand.

1. Title: done. It now has the condition that the set avoids all points of cut points.
2. Cut points and "k parts can hide": done. The cut of T is stated and is proved in Section 4. The definition with weights on vertices fits the proof: some window has at least 1/N, so k <= N.
3. "Free groups" in part 2: done. The claim page now names two other groups, and the proof says "non-abelian free groups".
4. Degree at least 2 in Section 4: done. Covering, pieces and packing hold for degree 2 as well.
5. Amenability and ends: done. |B(n)| = 3·2^n - 2 is right (1, 4, 10, ...), and both groups have h = log 2. That the lamplighter group has one end is marked as known; I did not look up a source.
6. "Only growth": done. It now says up to constants, and in the two usual cases of growth.

Optional remarks: all done.
- Sets instead of weights: right. For A = B(R) the part seen lies between 1/τ and |B(r)|/|B(R)|, and these agree up to constants in both cases (r >= 1 in the first).
- One neighbour above and two below: stated.
- Distance formula: the reason is right. The way up a, down a + c, up e ends at -k and has length 2a + c + e = 2j + k. A way that reaches -c before a has length at least 2a + 2c + k, which is not less, as c >= e.
- Wording of the condition on sections: clear now.

Not checked, as before: the arXiv references on coarse separation and the remark on the web searches.

## First reading: what was to repair (all done now)

**1. Title, second half (serious: false as stated).** "In a product of trees, connected sections cut the number of hidden parts from a^d to a^d - (a-1)^d." Connected sections alone do not do this. Take E = T^d, the whole product. It is compact and connected, and all its sections are connected. Equal weights on the a^d points of P^d (P a largest packing) lie in E, and a window sees at most one of them. So a^d parts hide in a set with connected sections. This agrees with part 3, where V = (a-1)^d and N + V = a^d. The needed condition, that E contains no point of cut points, stands in the text but not in the title.
Repair, for example: "in a product of trees, a set with connected sections that avoids all points of cut points hides only a^d - (a-1)^d parts instead of a^d".

**2. Claim page, "What part 3 says about windows": the cut points are not defined.** The paragraph introduces T, r and a, and then says "if it contains no point of cut points". For the ball T no cut has been named. It is also not said that the weights sit on vertices, which is needed: a piece cut at midpoints of edges can reach a little beyond the ball of radius r.
Repair: add "T can be cut at the midpoints of a-1 edges into a pieces such that the vertices of each piece lie in a ball of radius r; fix such a cut. k parts can hide in a set if there are weights on its vertices for which no window has more than the part 1/k."

**3. Claim page, part 2: "The second case contains free groups".** The infinite cyclic group is free and has |B(n)| = 2n+1. Repair: "non-abelian free groups", as in the proof.

**4. Section 4 against the claim page: the degree of the tree.** The claim page says "a regular tree" and mentions intervals; the proof assumes degree at least 3. The same proof works for degree 2: every vertex at a level below R still has a child, s = 2, and a(R) = 2 + a(R-2r-1). Repair: write "degree at least 2" in Section 4.

**5. Claim page, the answer about amenability and ends (small gap).**
- The page asks about the number of ends and gives no answer for part 2.
- For amenability the examples have different h: log 2 for the lamplighter group with these generators, log(2k-1) for the free group of rank k with free generators. A strict reader can say that the number still tells these two apart.
- Repair for both: compare with the free product of three groups of order 2. Its Cayley graph is the 3-regular tree, so |B(n)| = 3·2^n - 2. It has the same h = log 2, is not amenable and has infinitely many ends, while the lamplighter group is amenable and has one end (a known fact, to be cited).

**6. Claim page, "only growth for sets in a big ball" (small overstatement).** This is proved up to constants, and in the two named cases. For other growth, for example intermediate growth or e^(hn) times a power of n, the two bounds of part 2 do not agree up to constants, so it is not shown that the number depends on growth only. Repair: "and up to constants only growth for sets in a big ball, in the two usual cases of growth".

## First reading: optional (all done now)

- Part 2 is headed "Sets in a big ball" but speaks of weights. One sentence would close this: for a set A in B(R) the part seen by the fullest window is at least 1/τ, and A = B(R) gives at most |B(r)|/|B(R)|, which is the same up to constants in both cases of growth.
- Section 2, lamplighter group: say that each point of the tree has one neighbour above and two below; the count 2^(b+e) uses this. The distance formula is stated without a reason. One line is enough: for b >= a go up a, down a + c and up e in the first tree, which has length 2a + c + e = 2j + k; every path must reach the heights a and -c and end at -k, so none is shorter.
- Part 3 of the claim: "every set of points of E with some prescribed coordinates" is better as "for each choice of some coordinates, the set of all points of E with these coordinates".

## First reading: what I checked

**Section 1.** Both bounds. An infinite group with finitely many generators has geodesics of every length. Points in one window have distance at most 2r, so their places on the geodesic differ by at most 2r. For the other direction: a path with 2r+1 points is seen from its middle; otherwise the longest path has length at most 2r-1 and one of its middle points is within r of all others. Small cases: r = 0 (one point, second case empty), r = 1, and n = 2r, 2r+1, 2r+2. For the infinite cyclic group with generators ±2, ±3, the geodesic 0, 3, 6, ... gives the bound; nothing in the proof uses the shape of the ball.

**Section 2.** The programme is finite, has a solution and is bounded below, so duality holds; scaling gives 1/τ exactly. All three bounds hold. For r = 0 they all give |B(R)|, for r = R they give τ = 1. Both growth statements hold, with constants that do not depend on r and R. Lamplighter group: with the generators t and at, the lamps to the left of the walker with his place, and the lamps from his place to the right with his place, are the points of the two trees, so the Cayley graph is DL(2,2). The distance formula, n = 2j + k and b + e = j + k are right. Each tree gives 2^b or 2^(b-1) points (2^e or 2^(e-1)), so the factor 4 is right. The sum of (j+1)2^(-j) is between 1 and 4, so the count is 2^n up to constants.

**Section 3.** Step 1: the induction runs over the number of restricted coordinates and over all sections at once, as it must; compactness is used correctly, and intersections of subtrees are connected also with branch points. Step 2: the paths I_i stay in the chosen sides because a side is connected; the last case k = d says that c is in E. Step 3: d = 1 also with K empty and with Y empty; in the induction step the elements found lie in the union, and the double count is right. Step 4: the numbers are right, also if some a_i = 1. Test by hand for d = 2: a star with three legs, cut once on each leg (4 pieces), times an interval cut once. N = 8 - 3 = 5. The missed orthants at the three points either contain three different cells (one end piece each) or one of them already has three cells, so at least 3 cells are missed; the set with z_1 in the middle piece reaches 5. The set that attains N is compact, has connected or empty sections and contains no point of cut points; its number of cells is N.

**Section 4.** Covering, pieces and packing, and the induction that makes the three numbers equal. R = r+1 gives a = the degree for r >= 1 and the degree plus 1 for r = 0. For R = 2r the centre is still covered and the rest is empty. For R = 2r+1 the rest is the centre alone, at distance 2r+1 from the chosen vertices. The numbers a^d and N are right, and N is attained by the given weights.

**Claim page.** Apart from the points above, each sentence of the theorem is proved. The tone is honest: it says that parts 1 and 2 are simple, that part 2 is duality with standard coverings, and that the answer to the question is mostly no. The section on walls is clearly marked as the work of others and as seen in excerpts only; I did not check these references or the remark on the web searches. The comparison with the box is right: part 3 for intervals gives part 1 there.
