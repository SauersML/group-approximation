VERDICT: correct
REVIEWER: ref-sheets
PROVER: ga-arithmetic

## Summary

This is the fourth reading of the claim, the proof, the page and the picture. It missed one error about known results, which is repaired since; see "Later corrections" at the end. I know of nothing else that must be changed.

What the earlier readings found, all repaired since:
- first reading: seven points, among them a missing hypothesis in item 2, a missing step in item 6 (`a` is not a proper power in `pi_1(S)`), a known bound that was not cited (Proposition 8 of arXiv 1712.06671v2), and a false sentence about corners on the page;
- second reading: the new step in item 6 failed when `S_2` is a torus with one hole; now `P` is open and the step is right;
- third reading: one sentence on the page credited the wrong paper.

"Claim", "proof" and "page" are the three files. Everything was checked by hand from the texts. I ran no program and did not search the web.

## The two new sentences with computer data

Claim, end of "By computer", and page, end of open question 1. Both say what the program and the output say.

- **From winding numbers to empty regions. Correct.** The winding number is constant on each region. So four points with pairwise different winding numbers lie in four different regions, in every drawing. A tight drawing with `V` crossings is a connected graph with valence 4 on the sphere, so it has `V + 2` regions, and `V - 2` of them are empty. So "empty regions plus 2" is `V`. (`V = 0` cannot occur, because then there are only two regions.)
- **Winding numbers in the program. Correct.** They are the sums of the exponents of the three generators, and 0 for the point outside.
- **Which loops. Correct.** The function `canon` keeps one word for each loop up to rotation and direction and removes proper powers. The first letter can be taken positive, because the inverse word is also considered.
- **Crossings.** I read `linked`: the two lines are compared at the first and at the last common vertex, for both directions, and each crossing is entered once. This is right.
- **Sheets.** I read `degree`: it tries 1, 2, ... sheets, keeps the partial permutations injective, and forbids equal sheets at the two visits of a crossing. On a sphere with holes a partial covering of the graph can always be completed, so this gives `D(a)`. With `V` as the upper limit, "None" means more than `V` sheets.
- **Sums.** 18 + 60 + 390 + 1356 + 8514 = 10338 loops, and 18 + 30 + 108 + 126 + 246 = 528 with equality. "More than V" is 0 in every line.
- **Counts by hand.** Length 4: the exponents are 2, 1, -1 up to direction, which gives 3 · 2 · 3 = 18 loops. Length 5: 6 · 4 = 24 for the exponents 3, 1, -1, and 6 · 6 = 36 for 2, -2, 1, together 60. Both agree with the output.
- **Origin of the output.** `empty2.out` does not have the form that `four_holes` prints. It was written by an older script, `empty2.py`, which uses the same functions `linked`, `degree`, `words` and `canon`. By reading, both do the same test; the older one also tries length 3, where there are no loops. It has a time limit, but no line is marked "STOPPED", so the search was complete.

## Item by item

**Section 0. Correct.** Crossings correspond to pairs of lifts up to deck transformations, because a deck transformation that keeps a pair of different lifts would give torsion or a common axis. (0.1) is right.

**Item 1. Correct.** Checked: the labels determine the covering; (1.1) for regions that meet a crossing twice; regions that are not discs; regions with punctures; which half needs tightness; that the covering is connected.

Small cases:
- Spiral with 3 turns: corners 1, 3, 3, 1. With labels 0 on the segment and 1 on the spiral, the sums of `c` are 1, 1, 1, 1.
- Spiral with 4 turns: corners 1, 3, 4, 3, 1. The middle ring has sum 0.
- Spiral with 2 turns: corners 1, 2, 1. Ring 1 has both corners at the same crossing.
- `a b a b^-1` on a torus with one hole: the region between the parallel strands is an annulus with 1 + 1 = 2 corners. Two sheets are enough, as in figure 12 of the compared paper.

**Item 2. Correct.** The hypothesis is what the proof uses. It also excludes an empty disc that touches itself along a side, so each side has at most one condition.

**Item 3. Correct.** Checked: the choice of `f(E)`; that the two visits at a vertex are different points of `A`; `N(E) <= 1 + N(P(E))`; the count `2 + 4h`; the order of the completion; that coverings of `K` extend to `S`.

**Item 4. Correct.** Checked: the drawing, the free basis, tightness by winding numbers, both lower bounds, the upper bound, and (4f).

| turns | rings with points | sheets |
|---|---|---|
| 2 | 0, 1, 2 | 2 |
| 3 | 0, 1, 2, 3 | 2 |
| 3 | 0, 1, 3 | 3 |
| 4 | 0, 1, 3, 4 | 2 |
| 4 | 0, 2, 4 | 3 |
| 4 | 0, 1, 4 | 4 |
| 4 | 0, 3, 4 | 4 |

The number of cases in the computer check fits its description: 1 + 3 + 7 + 15 + 28 + 49 = 103 for `m = 2, ..., 7`. The output `lift.out` says "cases 103 different 0".

**Item 5. Correct.** For `m = 4` the whole needs 2 and the part (3 turns, points in its rings 0, 2, 3) needs 3.

**Item 6. Correct.** Checked: that the curve is well defined; that it is not a proper power, also if `S_2` is a torus with one hole; tightness in `S`; the parity argument for the lower bound; the choice of generators with both signs; the order of multiplication; both cases of the upper bound.

Small cases:
- `n = 1`: `d = 3`, `y` is `j -> 1-j`, path 0, 1, 0. Two sheets are impossible, because `S_1` is a region with one corner.
- `n = 2`: `d = 3`, path 0, 1, 2, 0.
- `n = 3`: `d = 5`. Four sheets are impossible, because a cycle of length 4 is odd.
- `n = 4`: `d = 5`, and not 7.

## Comparison with arXiv 1712.06671v2

- Their question (lines 81 to 88 of the text file) is answered, and the answer is no. Fair.
- Their expected value `2n - 1` (lines 703 to 706) is wrong for `n >= 4` and right for `n = 2` and `n = 3`. The claim says exactly this. Fair.
- Theorem 11, Proposition 8 and Theorem 2 are quoted correctly.

## The page and the picture

On the theorem, the page says the same as the claim and not more than is proved. The credit for "two floors are enough" in line 53 is right now. The svg is right, and the png has been rendered again with the corrected texts.

## What I could not check

- the statements about the papers of Patel, Das and Kabiraj, Gupta and Kapovich, beyond what arXiv 1712.06671v2 and 1501.00295v1 say about them;
- the web searches;
- the runs of the programs. I read the programs and the outputs, but did not repeat the runs.

## Repairs: must

None.

## Repairs: would be nice

1. Claim, line 41: say that the words are in the three standard generators and that loops are counted without direction. "A word of length at most 8" depends on the generators. (Done since.)
2. Run the final program once with the argument `empty` and keep its output, so that the published numbers come from the published program. (Reported as done; see below.)

## Later corrections

After the fourth reading I read the text of Gaster, *Lifting curves simply*, arXiv 1501.00295v1.

**An error that my earlier readings missed.** Patel's bound, linear in the length of a geodesic, needs a surface without punctures. With a puncture, Gaster's Theorem 4 gives a lower bound that is exponential in the length, so no linear bound can hold. The claim gave Patel's bound without this condition. The page said "In general", which was my own suggestion in the second reading, and it was wrong. Both are repaired: the claim and the page now restrict Patel's bound to surfaces without punctures and cite Theorem 4, and the page now says "the length of the word" in open question 3. The theorem and its proof do not use any of this.

**Three additions to the claim, all confirmed.**
1. *Credit to Gaster for item 5.* The part in item 5 is his curve `a b^n` with `n = m-2`. His Proposition 6, with the step to larger surfaces in his proof of Theorem 2, gives the lower bound `n+1 = m-1`. His remark after Proposition 6 also states equality, as the "Examples" say.
2. *The conjecture `d(a) < 2 n(a)`* of Neumann-Coto and Robles Arenas is quoted correctly (page 13; the introduction asks for `<= 2 n(a)`). It is not settled here. On a sphere with punctures it follows from their Proposition 8.
3. *The computer search:* the words are in the three standard generators, and loops are counted without direction. This is what the program does.

**The run of the published program.** The prover reports for word lengths 4 to 8: 18, 60, 390, 1356, 8514 loops, with `V` sheets in 18, 30, 108, 126, 246 cases and more in none. These are the numbers in `empty2.out`. I did not see this output myself.
