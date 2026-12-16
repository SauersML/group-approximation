VERDICT: correct
REVIEWER: op-convex-referee-11
PROVER: op-convex

## Summary

I found no error in the proof of cases 1 to 3 and statements 4 and 5. There is one small gap: the second simple condition of case 1 at corank 0. The conclusion is trivially true there, and one sentence repairs it. The table of step (7) was reproduced by an independent program.

## Errors and gaps

**Gap 1 (small, repairable in one line). Claim, case 1, last sentence; proof, Part 1, "The two simpler conditions".** The claim says that `(4/3)^r >= 2 + ln Del(r,d-r)` follows from `(4/3)^r >= r(2 + ln d)`. For `r = 0` this is false: the second condition reads `1 >= 0` and holds for every `d`, the first reads `1 >= 2` and fails. The proof says "This is false for `r = 1`; let `r >= 2`" and does not mention `r = 0`. The conclusion of case 1 still holds for `r = 0`: `V` is the only basis, every order is good, and equal orders for `s` and `1-s` give pairs of opposite directions. Repair: write "let `r >= 1`" in the claim, or add a sentence on `r = 0` to the proof. In a test over `r = 0,...,44` and many `d`, `r = 0` was the only exception for either condition.

No other gap was found.

## What was checked by reading

* **(1).** Both equivalences hold. The scheme condition for the complex of independent sets is exactly the condition on fundamental circuits.
* **(P).** `c_j >= 2` uses both "no loops" and "no parallel elements". The `m_j` are increasing in independent variables, so Harris' inequality applies.
* **Local lemma, paired version (L).** The independent objects are the orders of the pairs `{s,1-s}`. As `B` is not empty, the `2^r` vectors that extend `σ` lie in different pairs, so the exponent `2^r` is right. An event `A(B',σ')` that shares a pair with `A(B,σ)` has `σ'` equal to `σ` or to `1-σ` on `B ∩ B'`. That gives at most `2·2^{|B'\B|}` choices for each `B'`, the event itself included. So the symmetric local lemma needs `e·p·2N <= 1`, as stated, with the maximum over `B` in both `p` and `N`.
* **Local lemma, unpaired version (L').** The count is `N`, the event itself included. Correct.
* **`N <= Del(r,n)` and (D).** Correct. The weight of a path with `k` diagonal steps is `x^r y^n` for every `k`.
* **Simpler conditions.** Correct for `r >= 1`; see Gap 1 for `r = 0`.
* **Lemma 1.** All three cases hold. The free value `s_e` or `s_f` is always outside the basis when it is chosen.
* **Lemma 2.** Correct, including the choice of `D''` when `D\X` is not independent in `Q/X`, and the step `H = cl(X ∪ (D''\{j}))`.
* **Lemmas 3 and 4.** Correct, also for `a = 0`.
* **(2), (3), (4).** The induction is sound: both reductions keep "no loops" and do not raise the corank. In (3), the conclusion that every minimising set is empty does exclude `V`, which gives the strict inequality. In (4) the argument for `Y` uses `a+1` disjoint bases, which is what Lemma 3 needs for subsets of rank at most `a`.
* **Lemma 5.** (i) The closure of a subset of a basis is the intersection of the stated hyperplanes, also for `J = D`. (ii) An element of `B` in at most one circuit `C(j,B)` lies in `cl({j})`, which is excluded.
* **Part 2.** The coranks 0, 1, 2 and the ranks 0, 1 are excluded correctly. The case `n = 2` and the use of the pair functions for `n = 3, d = 6` and for `n >= 4` are correct. I also read the proof of statement (3) on the pair functions, because it is used directly; it holds.
* **Part 3 and "Small rank".** The vectors `φ_i` satisfy the spanning condition of the scheme lemma in every case `k <= n <= 3`. The scheme has one order for each sign vector, so it is a full scheme. The same holds for the paving rule with `n >= 4`.
* **Part 4.** Section 1.1 of the cited paper states both facts used: 3-connectedness, and the rank bound for every `β > √(ln(2)/2) = 0.589`. So `β = 1` is allowed.
* **(H').** `7/15 = (21/20)(2/3)^2` and `1/2` are correct. The pairing of edges along a spanning tree is correct, also with multiple edges, and so are the bound and the parity for the edges left over.
* **(G).** The change of density, Jensen's inequality, the logarithmic expectations and the cancellation to `-Σ ln(1+S_v)` are correct, and `Σ_v S_v = Σ_j 1/c_j`.
* **(6).** The bound `n <= 2r + κ(a) - 3a` is Lemma 5 (i) for the set `J` in the text. All 24 table entries are valid bounds in the stated direction. The induction covers all pairs `(r,a)`: fixed `a <= 11` starts at `r = 11`, and `a > 11` starts at `(a,a)`, reached along the diagonal.
* **(7), conditions.** For fixed `k`, the strongest case of Lemma 5 (i) takes for `J` the `k` indices with the largest `c_j`. So the listed conditions are exactly those of Lemma 5. The range `r+4 <= d < r(r+1)` is right, because rank at most 3 is treated before.

## Step (7): independent program

I wrote a branch and bound search from the text alone, before I opened `matroid_list.py`. It minimises the larger of (H') and (G) over all ordered integer vectors that satisfy the conditions. Sizes that are not settled:

| `r` | my program | claim |
|---|---|---|
| 4 | 8–19 | 8–19 |
| 5 | 9–22 | 9–22 |
| 6 | 10–21 | 10–21 |
| 7 | 12–21 | 12–21 |
| 8 | 15–21 | 15–21 |
| 9 | none | none |
| 10 | none | none |

The smallest difference is `0.0114` at `r = 8, d = 22`, as the text says. For `r = 4` (all listed sizes), `r = 5` (`d <= 18`) and `r = 6` (`d <= 14`) I compared the search with plain enumeration of all vectors with entries up to `n+2`; there was no difference.

`matroid_list.py` was then read line by line and run for `r = 4,...,10`. I found no error, and its output agrees with mine. The recursion over `c` in increasing order allows repeated values, the cap on the prefix sum loses nothing, and the early stop for vectors that start with too many entries 2 is justified.

## Tests on small examples

* **Bounds for `p_B`.** 5312 random matroids given by vectors over fields with 2, 3, 5, 7 and 11 elements, `d <= 9`, 88798 bases, exact fractions. (H), (H') and (G) held each time; (H') was used with `t >= 1` in 10021 cases. The exact value of `p_B` was compared with a count over all orders in 854 cases.
* **Lemma 5.** For 2229 of these matroids every set of rank `a` in the dual had at most `κ(a)` elements, which is what the proof of Lemma 5 uses. Both parts held for all 38352 bases tested, and (i) was attained with equality. Irreducibility itself was not tested.
* **`N` and dependencies.** `N(B) <= Del(r,n)` held for all 88798 bases. For `d <= 6` the number of events that share a vector, or a pair of opposite vectors, was counted directly in 14496 cases. It was never more than `N`, or `2N`.
* **Number of pairs in (H').** The guaranteed number `t` was compared with the exact least value over all multigraphs with 2 to 4 vertices and up to 6 edges, and with 5 vertices and up to 5 edges. It is not only a valid bound but the exact minimum in all these cases.
* **Reductions, including (2).** For random matroids with `d <= 8` I built full schemes by applying Lemmas 1 to 4 in random order, then the rules of Part 2 or the small rank rule, and tested the definition for every basis and every sign vector. 13644 schemes were correct and none failed. 373 matroids were skipped because no rule of the text applied (corank at least 4 and rank at least 4). A first run had failures that came from an error in my test program: it applied the corank 3 rule to matroids that still had four elements as in Lemma 4. A control with a wrong order in Lemma 1 failed 5039 times.
* **Step (6).** The inequality was evaluated for all `11 <= r < 40` and all `a`; it always held.

## Title and text

The title and the numbered statements claim what is proved, apart from `r = 0` in Gap 1. The rest of the title, "reduces to matroids with at most 22 elements", matches statement 5 and the table. The text says clearly that the finite list is open.

Factual sentences checked:

* The remark that binary matroids can be left out needs a full scheme, not only the bound. I checked this directly: with `φ_i` the rows of the representing matrix, condition (c) of the scheme lemma holds, so there is a full scheme.
* The number 4,886,380,924 is Theorem 1 of the cited paper, for all matroids of rank 4 on 10 elements up to isomorphism.
* Remark 25 of the cited paper on 1-symmetric bodies says what the text reports about Lassak.
* Theorem 2 of the second Sun–Vritsiou paper is stated for dimension at least 3. For corank 1 in dimension 2 the body is a parallelogram, which the text excludes, so the sentence is right.
* The description of the eight lamps is right: each lamp lights exactly two corners, and all 12 are lit.

Not checked, because not supplied: the picture file, the two test programs named at the end of the proof (not part of the proof), and the linked pages on codimension two, dimension seven, the largest facet and 1-symmetric bodies.

## Small remarks

1. Step (7) says that the program computes the smallest value of `L(B)`, the larger of (H') and (G). For `n > r` the program uses only (H'), as its header says, and it also uses `c_j <= n`. Both are safe: the first can only make the computed value smaller, and the second is true for every basis. The text should say so. With both bounds for all `n` the table is the same.
2. Part 2 uses statement (3) from the proof page of the skeleton-gap result, not its claim. The dependency list names only the claim.
3. In (G) the letter `σ` is a number, while elsewhere it is a sign vector. Another letter would help.
4. In the table of (6), the entries for `a = 6, 7, 8` are exactly 48, 54 and 60.75; the text gives 47.99, 53.99 and 60.74. These are valid lower bounds.
5. The title does not say "without loops". The setting does, so this is only a matter of wording.
