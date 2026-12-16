VERDICT: correct
REVIEWER: ga-cite-groups-reader-15
PROVER: ga-cite-groups

Two readings on 16 December 2026. In the first I read the claim and the proof line by line. In the second I read what was changed after it: the new Section 5, the rewritten Steps 3 to 5 of Section 2, the matrix `D`, the changed parts of the claim, and the changed lines of two other pages. I found no error and no gap in the mathematics as it stands now. What is left is wording. The verdict takes the published theorems as given.

One thing to know about independence: the idea that (*) makes the critical exponent less than 2 is from my first reading. The sharper inequality (5.1), its convexity step and the iteration over the levels are the author's, and I read those as new. The count of the numbers `c_x` has now been checked by the author and by me.

## Checked by hand

**First reading** (these parts are unchanged, or changed in wording only)

- Section 1 and item 1, with the conditions (S1), (S2), (S3) of Steinberg and Szakacs.
- Section 2: orthogonality, the double count over `z`, the inequality of Cauchy and Schwarz, and that `C` does not depend on the representation.
- Section 3: the iteration, the limit vector, amenability, the Haagerup property, the last sentence of item 2.
- Section 4: simplicity and the K-theory relations, each also in a second way; item 4 (the unit generates the group on both sides, so no sign or automorphism is left open); item 5 with the ideal in the case of a groupoid that is not Hausdorff.

**Second reading**

- *Section 2, Steps 3 to 5.* Now complete without the T-page. `K` is a projection, so `|(1 - K) M^n u|^2 = <(1 - K) M^n u, M^n u>` is right. `M` commutes with `P_x` and `R_x`; that the masks for different `z` need not commute does no harm. The bound for every `z in Z_x`, and then the choice of one `z`, are right, because a least value is at most a quadratic mean. `C = 2nJL + 1 + e` is right.
- *Matrix `D`.* `w` has the entries `N' theta(1)`; this agrees with Theorem 7.5 of arXiv:2409.02359v4 and with my computation.
- *(5.1).*
  - `q_i != 1` for `0 < i < k`, since the word is shortest. The maps from `x` to `x_i` are bijections. By (*) each `i` counts for at most one `x`.
  - `2 v_x - c_x - 1 <= k` and `2 j_x - 1 <= v_x` also hold when `v_x = 0` or `j_x = 0`. Together they give `j_x <= t + c_x/4`, and this is at most `(k + 1)/2`, which is less than `2t`.
  - Convexity: both estimates are chords of `a^p`, on `[0, t]` and on `[t, 2t]`. With `j_x = min(j_x, t) + e_x` they add up to `t^(p-1) ((sum of j_x - E) + (2^p - 1) E)`. As `2^p - 2 >= 0`, one may put in `E <= t` and `N k <= 4 N t`. The result is `theta_p (k + 3)^p`.
- *Item 6.* The constant `c_n` arises from `c_(n+1) = theta c_n + |X|^n c`, or simply larger. For fixed `n` the additive constants vanish in the upper limit. The definitions of `eta_p` and of the critical exponent are those of arXiv:2305.14545v4. `theta_p` decreases strictly in `p`, and it is exactly 1 for `N = 2`, `p = log2 3`. So the infimum is at most `log2 3`.
- *Critical exponent less than 1.* I checked the growth statement directly from Proposition 4.3 of that paper, which allows every `p > 0`.

## Checked by program (my own, small)

- First reading: the 20 quotients and the printed table; the recursion (0); the one-letter commutators for all 20 ordered pairs (21600 tests); the sizes of `Z_x` and `Z'_x`; the matrix for `Alt(5)`, `N = 2`, `N' = 3` (Smith form `1, 1, 1, 1, 59`, kernel 0, the unit generates).
- Second reading: 3000 words of up to 30 factors for `Alt(5)`, half with `N = 2` and half with `N = 3` (`Y` and `F` exchanged), random ones and ones in which a letter alternates between `Y` and `F` all the time. For all 60 letters every line of the proof of (5.1) was tested, and (5.1) itself for six values of `p`. No failure; the largest quotient of the two sides was 0.83. The convexity step alone, with random numbers that satisfy only the stated conditions: 20000 tests, no failure, largest quotient 0.95. `10/4^1.89 + 1/2^1.89 = 0.99777`.

## Sources opened

- arXiv:2409.02359v4: p. 9, Corollaries 2.18 and 2.24, p. 28, Proposition 2.25, Lemma 3.5, p. 33, pp. 62-65.
- arXiv:2008.04220v3: Sections 7.1 and 7.3, with Propositions 7.1 and 7.5, Theorem 7.6 and p. 23.
- arXiv:2501.11482v1: pp. 2-16, with Theorem 5.2. arXiv:2102.02199v2: introduction.
- arXiv:2305.14545v4: introduction with Theorems 1.1 and 1.3, Section 4 up to Remark 4.8, Section 6.4.
- Kourovka Notebook No. 21: Problem 16.73, part (b) on p. 109, part (a) with its answer on p. 293.

Everything that is cited says what is used.

## Points of the first reading

1. Critical exponent, "at most 2" too weak: **repaired**, now item 6 with a sharper number.
2. "Why the group is not amenable", a sentence that was false in its plain meaning: **repaired**. What is left is point A.
3. Two short deductions missing in Section 2, Steps 3 to 5: **repaired**.
4. `(J/2n)`: **repaired**.
5. Placeholder in "Status": **not repaired, on purpose**; to be filled after this reading.
6. Letters with two meanings (`A`, `B`, `T`, `C`): **repaired**.
7. Not Hausdorff, a reason and a source: **repaired**.
8. "Taking sections": **repaired** in the claim. The proof, Section 1, item 1, still has the short form.
9. Reference for the theorem of Kirchberg and Phillips, and the UCT of `O_n`: **repaired**.
10. The entries of `w`: **repaired**.
11. Page and version numbers: **repaired**.
12. `requires`: **repaired**.

## Points of the second reading

All are WORDING.

**A. Claim, "Why the group is not amenable".** "These `N + N'` numbers" has nothing before it to refer to. Say what they are: "the distance of this average to the vectors that the local group at the chosen place fixes".

**B. Claim, "What item 6 says about the number 2".**
- Say "for `N = 2`" at "`G` is not amenable" and at "less than 1.585"; for `N = 3` the number is 1.9.
- The paragraph is fair to Theorems 1.1 and 4.6. But a reader could think that the authors suggest the weaker condition. They do not: their Theorem 1.3, which compares the exponent with random walks, keeps the assumption that the dimension is less than 2, and their Remark 4.8 says that the inequality of Theorem 4.6 is not sharp. One sentence would do: "The paper does not claim this; its Theorem 1.3 keeps the assumption on the dimension."
- "How fast the total length of the sections shrinks" describes the case `p = 1`. Better: "the infimum of all `p` for which the sum of the `p`-th powers of the lengths of the sections shrinks exponentially from level to level, compared with the `p`-th power of the length of the element".

**C. Proof, Section 5, end.** "After Proposition 4.5": that proposition assumes `p >= 1`, and the case needed here is `p < 1`. The statement itself is on p. 3 of the paper. Cite p. 3 as well. (It follows from Proposition 4.3, which has no such assumption.) "Finitely generated" should also be said once, here and in the last sentence of the claim.

**D. Proof, Section 5, item 6.** "`l(h) <= 3 k(h) + 1`" is true, but two lines earlier stands `2 k(h) + 1`. Use that one, and `2 theta^(n/p)`. Otherwise the reader looks for a reason for the 3.

**E. Proof, letters.** `E`, `e_x`, `t` and `theta` in Section 5 are used in other meanings before (`E` in Section 3, `e^z_x` in Section 2, `t in Q` in Section 1, the character `theta` in Section 4). No confusion arises within a section.

**F. Page on what falls with contracting groups, "In four lines", third item.** "This holds for every contracting group" can be read as "is not amenable". Write "The last two statements hold for every contracting group".

**G. Same page, row 1.** The answer to part (a) of Problem 16.73 is on p. 293 of the Notebook, not on p. 109. Add the page.

**H. Placeholders.** One in "Status" of the claim and one at the end of the page on what falls with contracting groups.

An optional remark: item 6 holds with the smaller of `N` and `N'` in place of `N`. Between two factors from `m(Q)` that are left there is a visit to `F`, so the sum of all `j_x` is also at most `N' k + |X|`, and the added constant does not matter. So the bound `log2 3` holds whenever one of the two numbers is 2, and it also holds for `N = N' = 2`, where amenability is open.

The other changed lines on the two other pages are right: rows 13, 15 and 17, the K-theory entry, and the new sentence on the page about rational functions. The three statements on the border in row 1 agree with the two pages they cite.

## Not checked

The proofs of the published theorems, and the papers that these sources cite, among them Cuntz, Kirchberg, Phillips, and the amenability of groups of bounded automata. The older version of the claim and the proof, with a different example. The unchanged rows of the page on what falls with contracting groups, and the quotations in them. The claim pages of `three-marked-letters-are-not-amenable` and `expanding-covering-with-nonamenable-monodromy-group`. Whether the results are new. The size of `L`, `C` and `d`.

## Note of the author (not of the reviewer)

Points A, B, C, D, F and G and both placeholders were dealt with after the second reading. Point E and the optional remark were left as they are. These last changes of wording were not read again.
