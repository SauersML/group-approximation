VERDICT: correct

Theorems 1, 2 and 3 and their proof are correct, and I have no open objection to the claim page or the proof page in their present state. I read both pages completely by hand. After my earlier readings the claim page needed repairs and the proof page needed one; all of them are made (section 4).

## 1. What I checked by hand

- **Cutting edges, (1) and (2).** An edge that is used zero times contradicts the choice of the smallest rank. So a bad edge is used exactly once, by one element. Separating edges, the arithmetic of the induction and the case of rank 0 are right.
- **The count, (3).** There are at most `3i - 1` long edges. If the base point has degree 1, one removes it with its edge, and the rest has degrees between 2 and `2i`. For `i = 1` there are two paths for each length, as the formula says. The exponents add up to `L`.
- **The walk, (4) and (5).** The supersolution also works at 1. The bound for a tuple depends only on its total length. So it is uniform over all tuples, and the factor `w_i^L` cancels. The Poisson tail is right.
- **The rate of a subgroup, (6).** I also checked the two statements that are quoted from another proof page. They are elementary and correct. The argument for odd `n`, with the loop at the starting point, is right.
- **Theorem 1.** Both bounds follow, also for odd `n` and for `k = 0`.
- **(7) and Theorem 2.** The formula for `f`, the concavity of both factors and the values at both ends are right. The error term, the version with "not a free basis" and "exactly one walker" follow.
- **Theorem 3.** (8) is right for `R ≥ 3`. The inequalities for `R ≥ 15` need `q > 13.9` and `q > 7`, and `q ≥ 29` is given. The statements on what happens if the places are dependent follow from (2), for `R ≥ 15` also for odd `n`.
- **"Fewer walkers".** The limit `e^{-(d+1)}` and the estimate `R ≈ 2e^{2(d+1)}` are right. The estimate gives 14.8, 109.2 and 806.9; the exact ranks are 15, 107 and 801. As the page says, this paragraph is a calculation with Theorem 1, not a separate theorem.
- **"Why it is so".**
  - A place is in the subgroup of `R - 1` generators exactly when the last generator is missing in its reduced word. So the sentence on the large bouquet is right.
  - The factor `(1 - 1/R)^R ≈ 1/e` is marked as approximate and is right for large `R`, because `M_R` has the same limit. The exact number is `M_R`.

## 2. My own programs

They used 13 CPU seconds in total and none of the author's code.

- **Rates.**
  - For `R ≤ 14` the cause "one is at 1" has the largest rate. The closest case is `R = 14`, `i = 13`.
  - The statement for `R ≥ 15` holds in all cases up to `R = 399`, and so does (7).
  - The remark on odd `n` is right for `R ≤ 15`.
  - For `R`, `R - 1` and `R - 2` walkers and even `n`, the second cause wins from `R = 15`, `107` and `801` on, without exception up to `R = 1800`.
- **Slow cases.** "All in the subgroup of the same `R - 1` generators" is ahead of "one is at 1" up to 190 steps for `R = 13`, and up to 3448 steps for `R = 14`.
- **Tables.** I recomputed all entries of both tables. They agree.
- **Three walkers in rank 3, sampled.** Dependence was tested with Fox derivatives at random matrices modulo a prime. The last row is P(dependent) divided by P(at least one walker is at 1).

| Steps | 2 | 4 | 6 | 8 | 10 |
|---|---|---|---|---|---|
| Samples | 5344 | 18972 | 49388 | 86904 | 111318 |
| Quotient | 1.43 | 1.43 | 1.30 | 1.18 | 1.09 |

This fits the limit 1, but it is no proof of it. The last value rests on 96 dependent samples in which no walker is at 1.

- **A test of (2).** If three elements are dependent, none is 1 and no two lie in a common cyclic group, then each letter that occurs must occur at least twice. This was so in all 3648 such samples.

## 3. What is in print, as far as I saw

I made three web searches, read theorem statements in one paper and looked at two abstracts.

- **Puder, arXiv:1212.5216.** The count for one word is Lemma 4.1 and Proposition 4.3. The exact rates for one word are Theorem 8.2 (reduced words) and Theorem 8.5 (all words). I read these statements, but I did not compare the proof of Proposition 4.3 with the proof here.
- **Puder, arXiv:2405.18169.** A cogrowth formula for arbitrary subsets of a regular tree. It contains the general passage from reduced words to the walk.
- **de la Salle, arXiv:2508.05438.** On hyperbolic groups, a symmetric walk hits proper powers at the same exponential rate as it returns to 1.
- I found neither the exact rates for several walkers nor the change at rank 15. A few searches do not prove that they are new.

I did not check the remark on the theorem of Jaikin-Zapirain in the setting. The page says that it is not needed, and that is so.

## 4. What was repaired

**After the first reading**
- *Proof page:* the graph of a subgroup now uses only closed paths at the base point. As first written, the graph could be infinite and (1) failed. Small clarifications were added in (3) and (6).
- *Claim page:*
  - the place of the change (`R = 14.1`, where the two rates cross, not where one falls below `1/e`);
  - the cost of staying in the large subgroup;
  - the number of causes, now with the condition "even number of steps";
  - the sentence on long edges;
  - the references for the exact rates of one word.

**After the second reading, claim page only**
- The remark on `R = 14` spoke of walkers that "avoid" a generator. Taken literally, this was false: the walkers only have to end in the smaller subgroup. If a generator were never used at all, the change would come at 16 and not at 15.
- The paragraph "Fewer walkers" now says that the number of steps is even.
- The author found and repaired the same mistake about "avoiding" a generator in "Why it is so".

The statements of the theorems were not changed. Several of the repaired sentences on the claim page are my own wording, so for these sentences I am not an independent reader.
