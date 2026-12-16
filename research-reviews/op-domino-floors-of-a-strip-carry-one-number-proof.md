VERDICT: correct
REVIEWER: strip-ref-1
PROVER: op-fluids

The three theorems are proved completely as written. This is the third reading. All corrections from the first two readings are in the text, and nothing is open.

## Files as read (sha256)

- claim: `5a435566ac8ddb41387bf59d05228143f37ea4500f477583d612ac77b85b73e2` (second reading: `ea88106ca2f4f0eb5fe15d9bc71e31062ecbf959446f174033578426387d2e27`, first: `a934a98cada8164180a20e4fae990244056572d110b97757375c77e9433774ca`)
- proof: `4c2816b630eaf0f3f4c485b1cd20c7893369a09f24b82c9cd55efed7eea46d9e` (second reading: `e8b713c8adb20f8c78e913cd8b3c6515854dc98cc22d5b6d46b69fb6d474a295`, first: `f4dfd4cfb5060cd991d4c230df8a04bdc2612503fa33ecd1d1cc8cd8958fe7e7`)
- op-one-free-square-makes-every-domino-floor: `16d15e3cddf7a984ebeb79f5094228f62ffb4045f482f51e92cc1c4f03e72c71`, its proof: `38ac12b99df3b82ffa799ace4f80511dae837e4c521ad8a0615c363a9bd49851`
- op-frozen-domino-floors-keep-all-but-one-line: `303b63d6b12775435a6928ca5aab939ba3bd87009183831774d11e69f8a10b9e`, its proof: `c96503f069831d7dec8388591d10a3807da39cb95d79940d7acf5b08a74191da`

## What was checked, with reasons

**Section 1, the number.** Let `p_x` and `q_x` be the numbers of dominoes cut by the line `x` with the white cell on the left and on the right, and `v` the number of vertical dominoes in the column `x`. Then `w_x = v + p_x + q_{x−1}` and `b_x = v + q_x + p_{x−1}`, and the difference is (2). For odd `x` this gives `f_x = n − ⌈k/2⌉ + ⌈k/2⌉ − ⌊k/2⌋ = n − ⌊k/2⌋`, so (3) holds for both parities. Row floors: for even `x` the four cases (row even or odd, in `Y` or not) give `f_x = #(even rows in Y) − #(odd rows not in Y) = |Y| − ⌈k/2⌉`. The two extreme floors are unique, because (1) is an equality on every line. With a white hole in the column `x_0` one white cell is missing on the left side of the count, so the number drops by 1 at `x_0`, from left to right.

**Heights.** On the lower rim the step to `(x, 0)` has the cell `(x, 1)` on its left, which is black for even `x`; so the values are 1 for even and 0 for odd `x`. The way up along a line gives `b_x − w_x + 4f_x`. I worked out (4) in the four cases (`k` even or odd, `x` even or odd): `4n − 2k + 1`, `4n − 2k` for `k` even, and `4n − 2k`, `4n − 2k + 1` for `k` odd. The bound `3k + 1` follows from at most `k` steps of size at most 3 from a rim value 0 or 1. Around a white hole all four sides count −1, so the sum is −4.

**2.1.** White cells of `A` have all neighbours in `A`, also the hole itself, so every wall has its black cell in `A`. Each case was checked with signs:

- closed way against the clock: length equal to 0 or −4; with the clock: `A` is outside, so no hole inside, length equal to 0;
- infinite way: the corners are different, so it leaves every finite part and stays on one side of the hole, where (4) holds and heights are bounded;
- from one line of the rim to the same line: the length plus a number in `{−1, 0, 1}` is 0 or −4, so the length is at most 1, but it is at least 3. This also holds if the hole is in the region, because the changes along the rim do not depend on the hole;
- lower to upper rim: `A` is towards the left end, the other part has no hole and contains full lines far to the right, so (4) holds on all of its rim with the right number; `2k − 1 ≤ 4n − 2k + 1` gives `n ≥ k`, against `n + 1 ≤ k`;
- upper to lower rim: the same with the left number, `4(n + 1) ≤ 2`, against `n ≥ 0`.

For `k = 1` a way from rim to rim is a single vertical step, and both inequalities still give the contradiction. For black holes the shift by one column exchanges the colours.

**2.2.** The hole has degree 0 or 1 in the symmetric difference, so it is never on a cycle. The first white cell `c` of the path on `C` is the only one on `C`, and the black cells of the path before `N(c)` are partners of cells outside `C`. So the argument of the quoted Section 3 applies, with the path beginning at the hole in place of the ray. The quotation is correct. The last path begins with a domino of `N'` and ends with one of `N`, so it is an `N`-path.

**2.3.** The compactness argument is complete: finitely many positions for the holes and the columns after an even translation, a pointwise limit that is again a floor with a hole, and finitely many moves that are copied to `N_i` for large `i`. In the `w` columns outside the touched cells `N = N'`, so the result agrees with `N'_i` there too. The numbers `R` and `c` depend only on `k` and `w`.

**3.1.** (5) was checked for all pairs of parts of `K`; the only pairs that need the distance are those between `K_1` and `K_2`, with `d ≥ b − 1 − a ≥ 6k + 2 ≥ |H(p)| + |H(q)|`. The minimum exists, because `H` is bounded. Each edge changes `h` by a number that is 1 modulo 4 and lies in `[−3, 1]`. The side with −3 is the same for both cells next to it, and never on the rim. The columns `x ≤ a` have all four corners in `K_1`, so also the dominoes across the line `a` are those of `M`.

**3.2.** The number of the left floor is `n + 1` and that of the right floor is `n`, as needed for a white hole. In the rows other than `y` the two row floors are the same, so the dominoes that pass above or below `s` agree. `b − a ≥ 12k + 11` is enough.

**4.1.** `N_t` and `N_{t+1}` are both equal to `M'` for `x ≤ tW` and both equal to `M` for `x ≥ (t + 2)W`; this leaves `2W − 1` columns, with both holes in them. Each cell meets a bounded number of values `t`. The holes of `N_t` and `N_{t+1}` are different, so there are infinitely many moves in both directions.

**Theorem 2.** The four cases of a crossing (white to black or black to white, to the right or to the left) were worked out; a white hole that crosses to the right adds 1. A passage that comes from the left end and returns to it touches only finitely many cells to the right of any line. In the case of equal numbers `0 < n < k` holds because the floors with the numbers 0 and `k` are unique, so the floor `X` exists. The version with one passage keeps the far right side and enters and leaves at the left, which agrees with the necessary condition. Small cases: for `k = 1` there are only two floors, one passage apart. For `k = 2` only the number 1 has more than one floor; all dominoes upright and two lengthwise rows with the numbers 1 differ at both ends and need two passages. The constant is at most `k` times the one for a single passage.

**Theorem 3.** Of the possible doubts I checked these.

- *`U ∖ U'` is finite:* an infinite component of the smaller remainder that met `U` in an infinite set would contain a ray towards `e` and belong to another end, which is impossible.
- *The signs of `μ`,* with the words of the claim, on two examples of my own. (a) `k = 1`, white cells at odd `x`, `M = {…, {0,1}, {2,3}, …}` with the number 0, `M' = {…, {1,2}, {3,4}, …}` with the number 1. Remove the cell 2. At the right end the edge `{2,3}` is in `M` with its white cell inside: `+1`. At the left end the edge `{1,2}` is in `M'` with its white cell inside: `−1`. This is `±(n(M') − n(M))`, and a white hole that walks from left to right does it, or a black one from right to left. (b) Three rays `a_1 a_2 …`, `b_1 b_2 …`, `d_1 d_2 …` attached to a white vertex `c`; `M` contains `{c, a_1}`, `M'` contains `{c, b_1}`, and they agree on the third ray. Remove `c`: `μ = −1, +1, 0`. The bound is 1, and one white hole from the end of `a` to the end of `b` is enough.
- *The bound:* contributions `±1` at every end, and for `μ(e) = 0` their number is even. A passage from an end back to itself counts twice there, with −1 and +1. A finite graph has no passages and the bound 0, so it is no exception.
- *Strips:* `Σ|μ| = 2|n(M) − n(M')|`; with equal numbers the bound is the number of ends where the floors differ far out, which is 2, 1 or 0. This is Theorem 2 with the stated exception.
- *`Z^d`:* one end, `μ = 0`. The quoted Theorem 1 says what is used.
- *Trees:* the quoted Theorem 3 says what is used. The difference is a flow of size 1 along each of the `r` double rays, so `|μ| = 1` at their `2r` different ends and 0 elsewhere. The bound is exactly `r`, and the exception does not occur.

**New places, second reading.**

- *The number without signs (plain words, Theorem 1, the lines after (3)).* With `p` white and `r` black cells of the column `x` covered to the right, `f_x = p − r`, so by (3) `n(M) = f_x + b_x = p + (b_x − r)`. This is right for both parities. For `k = 1` and the number 1 the count is 1 on odd lines (a white cell whose domino is cut) and 1 on even lines (a black cell whose domino is not cut). For a row floor each row of `Y` counts 1 on every line and each other row 0.
- *Remark after 2.1.* Without a hole the partner of the first cell `s` also lies in `A`; then again all neighbours of white cells of `A` are in `A`, `A` is connected, and the walls have their black cell in `A`. All sums around regions are 0. A way from the lower to the upper rim gives `2k − 1 ≤ 4n − 2k + 1`, so `n ≥ k`; one from the upper to the lower rim gives `2k − 1 ≤ 1 − (4n − 2k)`, so `n ≤ 0`. So the floors with `0 < n < k` are liquid. For the number `k` an arrow from `(x, y)` ends at `s'` with `s' + (1, 0)` next to `(x, y)`, so at `(x − 2, y)` or `(x − 1, y ± 1)`; for the number 0 it is the mirror image. Every arrow changes the column in the same direction, so there are no round trips. The new text of "One surprise on the way" says exactly this.
- *The bound in 3.2.* For `b − a ≥ 12k + 11` the interval from `a + 6k + 5` to `b − 6k − 5` contains at least two columns, so a white cell of the row `y`. Its two neighbours on each side lie where both floors consist of rows. So the bound is right, also in 4.1.
- *Half-sentence on the rim in 2.1, note on trees, the letter `q`:* correct, and `q` is used everywhere in Section 6.
- *Sources.* The data of the paper of Sikora and others are correct, and its Section II.D says that the flux changes by exactly one unit when a monomer is taken once across the periodic boundary (there for the diamond lattice). In the paper of Rasmussen and Ruelle the transfer matrix anticommutes with the variation index, so its sign alternates from row to row; earlier descriptions of the sectors are named in the note at the end of their introduction. The text agrees with both.

**New places, third reading.** Three places changed. *Known:* `n(M) − k/2` is the variation index up to a sign that alternates with the lines. This is right: with white counted `+1` and black `−1`, half the signed sum over the column of `+1` for each cell covered to the right and `−1` for each other cell is `f_x − (w_x − b_x)/2 = n(M) − k/2`. *Definitions:* *arrow*, *liquid* and *frozen* are now introduced, in agreement with the two quoted pages. *4.1:* `W = 12k + 12` is even, large enough for 3.2, and depends only on `k`, as `c'` must.

## Programs

I wrote an independent program (`check.py`, next to this review; pure Python, under one second). All four parts have run, and none found a contradiction.

- *Windows (Theorems 1 and 2).* All floors of a window of `m` columns, with dominoes that may stick out at both sides, for `k = 1` (`m = 1, 6`), `k = 2` (`m = 1, 2, 3, 5`), `k = 3` (`m = 1, 2, 3, 4`) and `k = 4` (`m = 1, 2, 3`; 171 floors for `m = 3`). The number is the same at every cut and lies between 0 and `k`. From each floor with a hole outside at one end, all states were found that can be reached. For white and for black holes these are exactly the floors with the same number if the hole ends at the same side, and exactly those with the number changed by 1, with the predicted sign, if it ends at the other side; from the extreme numbers a hole cannot enter at the side where this would leave the range from 0 to `k`.
- *`μ`,* computed from the words of the claim, against `n(M') − n(M)` at the right end and `n(M) − n(M')` at the left end: 1000 random pairs of windows with 4 columns for each of `k = 1, 2, 3`, at every inner cut. Always equal.
- *2.1.* 140 random floors with a white hole in long pieces (`k = 1, …, 5`, 42 to 120 columns): every white cell at most 6 columns away from the hole was reached each time.
- *3.1.* For `k = 1, …, 6`, all pairs of cut patterns with the same number, both parities of the first line and all gaps up to `6k + 5` lines: every gap of at least `k` lines was enough (for `k = 1` every gap). The page asks for `6k + 2` lines, so there is much room.

What this does not show: a window does not see whether two floors differ far out, so the difference between 1 and 2 passages for equal numbers, and the constant `c(k)`, were checked only by hand. The same holds for Theorem 3 on other boards than strips. The verdict rests on the reading by hand.

## The weakest point

2.1 carries everything: without it the windows in 2.2, 2.3 and 4.1 do not work. Its proof is a complete list of cases, but short. The least visible step is that (4) also holds along the rim of a part that is cut off by a crooked way; the text now says why. The constant `c(k)` comes from compactness, so nothing is known about its size; the page says so.

## Required corrections

None.

## Corrections made after the earlier readings

*First reading, six:* the title (the numbers tell the number of passages only if they are different); the plain-words description of the number, which was wrong for odd `k` as a bare signed count; the words of the definitions for a graph `G`; the letter `q` in place of `d` in Theorem 3; the sentence on conserved quantities under *Statistical physics*; the source for the number in Theorem 1.

*Second reading, two:* the constant `k/2` in the sentence on the variation index belongs to `n(M)` and not to the signed number (this fault was in the wording that I had proposed), together with an unclear "it" in the same paragraph; and the words *arrow*, *liquid* and *frozen*, which were used but not introduced.

## Optional remarks

None open. The earlier ones were taken up.

## Sources and earlier work

Queries (web, 2026-12-16):

1. Saldanha Tomei Casarin Romualdo "Spaces of domino tilings" flux flips Discrete Comput. Geom. 14 (1995) 207-233
2. domino tilings of strips and cylinders flux flip connectivity infinite strip dimer coverings
3. monomer vacancy motion in dimer covering quasi-one-dimensional ladder strip winding number sector vacancy hopping
4. Rasmussen Ruelle "Refined conformal spectra in the dimer model" variation index Lieb transfer matrix sectors strip
5. perfect matchings infinite graph ends flow difference of two matchings dimer slope flux per end classification moving monomers to infinity

Found:

- The bibliographic data of the paper of Saldanha, Tomei, Casarin and Romualdo are confirmed. That equal flux is the exact condition for being joined by flips in planar regions is credited to them in later work of Saldanha. I saw this in search extracts and did not read the 1995 paper itself.
- The variation index of Rasmussen and Ruelle (taken from automatic summaries of the HTML version of arXiv:1207.0385; the prover reports that he compared the formula with the text of the paper) is `½ Σ_i (−1)^i σ_i`, where `σ_i = 1` if a dimer crosses the cut at the site `i` and `−1` otherwise. This is `n(M) − k/2` up to a sign that alternates with the lines; it takes the `k + 1` values `−k/2, …, k/2`, its absolute value is conserved from row to row, and each extreme value has exactly one pattern. They do not consider a moving hole.
- Vacancies in dimer coverings of the square and triangular lattice that only slide: arXiv:0706.1016, arXiv:0801.4265, arXiv:0801.4718. None of them treats strips or vacancies that come from infinity.

We found no earlier statement of Theorems 2 and 3. MathSciNet was not checked. The two pages on crowds and on sliding puzzles that the claim mentions were not part of this review.
