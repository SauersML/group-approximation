VERDICT: correct
REVIEWER: hide-ref-2
PROVER: op-frankl

The Theorem is proved completely, and every sentence on the claim page is now proved or marked as open. At the first reading the verdict was "needs repair", because of one sentence on the claim page (item 1 below); it has been repaired. Everything was checked by hand, no program was run.

## Second reading

I read both pages and both pictures again in their repaired form.

- **Item 1 (the sentence on small shapes): done.** Section 2 now has 0 < w <= 1/m. The last corner is (m-1)(1+w) <= m-w exactly because mw <= 1, and the parts on segments, lines and windows hold for every such w. Test for m = 3, w = 1/6: the last corner is 7/3 <= 17/6, and the window [0,1] x [1/12,13/12] sees half of S_0 and half of S_1, together w². So part 2 holds for shapes as small as one likes. The new sentence after the Theorem is right: the largest possible value (as a supremum) over shapes of positive area with ω(E) <= δ does not grow when δ falls, it is at least 2m-1 and at most (2m+1)/(1-δ), so its limit lies between 2m-1 and 2m+1. The title agrees with this.
- **Item 2 (area instead of number): done** in the title, in the first paragraph and in both pictures.
- **Item 3 (vertical line through z): done.**
- **Item 4 (page half-window-sees-a-third): done.** The second open question now says 4 = m² without connectedness, which is right, and its summary of the general case agrees with the new page.

*The paragraph on the smaller squares in Section 4 of the proof of half-window-sees-a-third* is correct. Let w = 1/2-δ. For s <= 1/2 the window loses the part min(1,s/w) = s' of the square in the first column, sees the second column completely, the part s' of the third and nothing of the fourth. For s >= 1/2 it sees nothing of the first, the part 2-s' of the second, the third completely and the part s'-1 of the fourth. The rows behave in the same way. At s = 1/2 both definitions give s' = 1. These are the same parts as for the original squares, so the four formulas hold in units of w²; I derived all four again. As s' and t' lie in [0,2], no window sees more than w², a quarter of the total area.

One optional remark: in "Part 3 says |E|/ω(E) <= (2m+1)/(1-ω(E))" one could add "for 0 < ω(E) < 1". The sentence after it only uses small ω(E), so nothing depends on it.

The rest of this report is the first reading, unchanged.

## To repair (first reading; all done)

**1. Claim page, after the Theorem: "For small shapes the true number lies between 2m-1 and 2m+1."** This is stated as a fact but not proved as written, for two reasons.

- Lower bound. The only shape given in Section 2 has w = 1/m, so ω(E) = 1/m². It is not small. That 2m-1 is also reached by small shapes is true, but it is said nowhere.
- Upper bound. Part 3 gives |E|/ω(E) <= (2m+1)/(1-ω(E)). For every shape of positive area this is more than 2m+1. Only the limit for ω(E) -> 0 is 2m+1.

Suggested repair, in the proof, Section 2: replace "Let w = 1/m" by "Let 0 < w <= 1/m", and "we are at (m-1)(1+w) = m-w" by "we are at (m-1)(1+w) <= m-w" (this is the same as mw <= 1). Nothing else in Section 2 uses w = 1/m; I went through it again with a general w.

Suggested repair, on the claim page: "The squares in part 2 can be as small as one likes, and part 3 says |E|/ω(E) <= (2m+1)/(1-ω(E)). So for ω(E) -> 0 the largest possible value of |E|/ω(E) tends to a number between 2m-1 and 2m+1." (The limit exists, because the supremum over all shapes with ω(E) <= ε can only fall when ε falls.)

## Wording only (first reading; all done)

**2. Title of the claim and second line of the picture: "never sees more than one (square)".** Read as a count this is false: a window can see parts of two squares. Example for m = 3, squares of side 1/3, window [1/6,7/6] x [1/6,7/6]: it sees one half of the square in column 0 and one half of the square in column 3. Meant is the area. Suggestion: "never sees more than the area of one".

**3. Proof, Section 3:** "So E has a point above z on the line through z": say "on the vertical line through z".

**4. Page half-window-sees-a-third, second open question:** "as close to 4 = m² as one likes" can now be "exactly m²", with a link to this page.

## What I checked

**Section 1.**
- π is a permutation: q and r are the two digits of i in base m, and π exchanges them and reverses one. The lists for m = 2 and m = 3 are right.
- (a) The rows of the second kind end with (m-2-q)+(r-1)m, those of the first kind begin with (m-1-q)+rm; the difference is m+1, all others are m. For q = m-1 only r = 0 occurs, and then there is no second kind.
- The end of the range: if σ > 0, then s <= m-1 gives n+m <= m²-1, so column n+m exists. If n+m = m², then σ = 0 and the second bracket has the factor 0. The same for the rows.
- (b) If a row y lies strictly between k and k+m, then y-m < k and y+m > k+m, so all others have v = 0. Otherwise the sum is at most (1-τ)+τ = 1. The formula for the area seen is right.
- By hand for m = 3, in units of 1/9: (n,σ,k,τ) = (0,1/2,0,1/2) gives 1/2+1/2 = 1; (2,1/2,1,0.3) gives 0.7+0.3 = 1; (5,0.4,3,1/4) gives 0.75+0.1 = 0.85.
- Segments: neighbouring squares both have a side on the common line, so the union is a connected chain; the area does not change.
- Smaller squares: column n loses min(σ/m,w)/w = σ', column n+m shows min(σ/m,w)/w = σ', and the columns between are seen completely. The same in the rows with τ'. So the two brackets have the weights 1-σ' and σ', and v has the values 1-τ', 1, τ'. This gives exactly ω(E) = w² and |E| = m² w². The projections are disjoint, so (L) holds.
- Pushing a window back into the big square never loses anything.

**Section 2.**
- The last lower left corner is (m-1)(1+1/m) = m-1/m in both coordinates, and the coordinates only grow, so all squares fit.
- Lines: the projections of the pieces are intervals, each beginning where the one before ends. If a line meets two pieces, it meets all pieces between them, and two consecutive ones share their common corner on that line. This covers lines that contain sides or segments. Example m = 3, the line x = 1/3: side of S_0, segment, side of S_1, together the interval from 0 to 4/3.
- Windows: with S_i as the first square seen, s+1 < x+1+w, so S_{i+2} and all later ones are out of reach. The two parts of the height add up to at most 1, the widths are at most w.
- By hand for m = 3: the window [0,1] x [0.1,1.1] sees 7/90 + 3/90 = 1/9, exactly one square; [0.2,1.2] x [0.1,1.1] sees less.

**Section 3.**
- W_z meets E exactly for z in E-Q. The rows of E become longer by 1, so |E'| = |E|+b.
- Columns of E': the set is described correctly. If E has a point at height y0 to the right of T, then by (L) none in T or to the left of it. If E misses both rays, then p lies in the open quadrant (it cannot lie on the vertical ray, which E misses) and q does not, and the part of E in the quadrant is open and closed in E. This contradicts (C). The lower quadrant is the mirror image with q, and so is the case on the left. (L) on the vertical line through z then gives the contradiction.
- Formula: a rectangle a x b gives (a+1)(b+1). The L shape [0,2]x[0,1] with [0,1]x[0,2] has 3+2+2+1 = 8, directly 6+6-4 = 8. A segment of length a gives a+1. An L made of two segments of length 1 gives 3, directly 2+2-1 = 3. The staircase for m = 2 gives 3/4+5 = 5.75, and adding up its columns directly gives 5.75 too.
- Averaging: Fubini is used correctly, ω(E) is a maximum over all windows in the plane, and a, b <= m. If E is empty or has area 0 the inequality is trivial.

**Claim page and picture.**
- "At most m²" is right. The remark on the whole big square is right: there ω(E) = 1, and part 3 only says 0 <= 2m+1.
- The open question is marked as open. For m = 2 the answer 3 does follow from the cited page, for ω(E) < 1/2.
- Picture: all nine squares on the left stand at the places of the permutation 2,5,8,1,4,7,0,3,6 with side 0.3 < 1/3. The five squares and the four segments on the right are those of Section 2 with w = 1/3. Each of the two dashed windows has side 1 and sees exactly one whole square.

## The separate text on sliding (no influence on the verdict)

All numbers are right.
- c = 1-(1-h/2)² = h-h²/4 = 0.3 gives h = 2(1-√0.7) = 0.3267. The window on the diagonal is the best one.
- Area 4-(2-h/2)² = 2h-h²/4 = 0.6533-0.0267 = 0.6267. k = 2.089. p = 2+2 = 4. c+k = 2.389.
- After sliding: width 2, greatest height h, every line still in one interval, so p = 2.3267, below 2.389.
- "The windows then see more": now h = 0.3267 instead of 0.3.
- "p does not grow" is right for shapes that are connected and meet every line in one interval: the top edge rises once and falls once, the bottom edge the other way round, so the sum of all rises of f is at most the height of the shape.

Two remarks on the wording. "Exactly what we want to prove" is a figure of speech, not a number: what is lost is a-h = 1.67. And one may add that the slid shape is no counterexample by itself: with its own c = 0.3267 it has k = 1.918, and c+k = 2.245 is below p = 2.327.
