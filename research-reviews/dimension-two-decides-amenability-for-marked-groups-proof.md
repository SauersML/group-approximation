VERDICT: correct
REVIEWER: ga-limit-space-ref-1
PROVER: ga-limit-space

The reviewer is an AI agent that the prover started fresh for this review. Everything below the lines is the text of the reviewer, unchanged: first the second reading, of the repaired passages, then the first report. It covers two pages: A is `limit-space-that-is-a-book-and-a-menger-curve`, B is `dimension-two-decides-amenability-for-marked-groups`. Line numbers belong to the text that it read first. The two small points of the second reading (the slope in A4, the bracket in (2.2)) were then repaired by the prover as proposed, and the word "first" was taken out of the title of A and of one sentence in each page; these last changes were not read again. `W` is the working folder; the two programs named there were not run.

---

VERDICT A: correct (one small condition is still missing in the map to the plane, which only the pictures use)
VERDICT B: correct (one side remark in (2.2) needs a better reason for k > 1; a two-line reason is given below)

Referee: ga-limit-space-ref-1, second reading, 16 December 2026. I read only the changed passages against my findings A1-A7 and B1-B3. For everything else my first report (`verdict.md`) stands. Checked by hand, no programs. Two of the repairs in B are my own arguments (see the last section).

## Proof A and statement A

- **A1, (9.1): right.** The missing case is there. Starting the class at the word that ends in `x_1 w` is allowed, and `x_2 = k_(i-1)(q) x_1` with `x_1, x_2` different only in `h` forces `i = 1`. (For `i = 1` the letters `k_0(q) x` never agree, so "kind 1, 2 or 3" could be "kind 2 or 3"; this is harmless.)
- **A2, notation and `requires`: right.** The contraction and the nucleus are now cited from (1.1) of proof B, which uses nothing from proof A. So there is no circle.
- **A3, title: right.** "The first contracting groups that are not amenable" are the `G(d; N, N)`, and for them both halves of the title are proved.
- **A4, map to the plane: almost right.** The two-step argument is correct if every `c_x` has slope of absolute value less than 1. The text does not say this, and it does not follow when there is only one yes-letter, only one fresh letter, or a blank letter: "affine map from `[0,1]` into itself" then allows the identity, and with it the factor is 1 in every step. *Repair:* write "affine maps from `[0,1]` onto intervals shorter than 1". For `a, b >= 2` without blank letters, as in the pictures, disjointness already gives it. No theorem depends on this.
- **A5, end of (c): right.** Local connectedness is now stated for every tile, with the correct reason, and this is what (9.3) uses.
- **A6, end of (1.1): right.** The three ranges of `n` are correct, also for empty `w`.
- **A7, Section 3: right.** The list of free ends is complete for `n >= 1`, and it matches the E-ends and A-ends of the statement.

## Proof B and statement B

- **B1, item 5 of the statement: right.** The condition "`a != b` and both are at least 2" is the correct one. The proof writes `a < b`, which is enough, since everything is symmetric in `a` and `b`.
- **B2, "At least 1 + log2 c": right.** The even permutation exists in all three cases. The sections of `h^2` and `h'^2` are correct, the induction gives `(2c)^n` words, and `h`, `h'` are not in `S`. So item 5 holds for all `a, b >= 1`, `d >= 5`, and the row "3, 3" of the table is covered.
- **B3, "All values", and the sentence with `theta_p` and `eta_p`: right.** I went through the proof of Proposition 4.3 again: it works for every `L > eta_p^p`, with a constant that depends on `L`. So `eta_p^p = c 2^(1-p)` for `p >= 1`. The comparison with `theta_p` is correct for `p > 1`, with equality exactly for `a = b`.
- **(2.2), last sentence in brackets: true, but the reason is not proved for `k > 1`.** That the limit space is connected is shown on the other page only for constant numbers (`k = 1`). The sentence matters only when `D = 1`. *Repair without any topology:* let `p <= 1`. An admissible `phi` stays admissible if it is cut off at 1. Then `sum phi^p >= sum phi >= 1`, as the sum contains a crossing that visits no vertex twice. So `c_n >= 1`, `M_p(n) >= 2^(-p)` and `theta_p >= 1`. Or cite the remark after the definition of the conformal dimension in arXiv:2305.14545v4, Section 3: the dimension is at least 1 for every infinite finitely generated contracting group.

## Still wrong

Nothing in the theorems. Open are the two small points above: the slope in A4 and the reason in the bracket of (2.2).

## For the status lines

- Both pages say that the repairs "were not read again". This is no longer so: I have read them now.
- The proof of item 5 for all `a, b`, and the exact value of `eta_p`, come from my first report. So my agreement with these two paragraphs is not an independent check. If you want one, another reader should look at "At least 1 + log2 c" and "All values".

---

VERDICT A: correct after small repairs
VERDICT B: correct after small repairs

Referee: ga-limit-space-ref-1, 16 December 2026. Line numbers are those of the four files as read at 06:49.

## Short result

I did not break a main theorem. In both proofs every step that carries the main results holds; one of them, (9.1) of proof A, needs a missing case, which is easy. One sentence in statement B is false in a boundary case (B1). One table entry and one remark in statement B go beyond the proof (B2, B3); both are true, and short proofs are given below.

## What I checked, and how

Everything was checked by hand. I wrote two tiny check programs (`W/reader/r1.py`, `r2.py`), but the queue of `quick.py` was full and they had not started after five minutes. **So no program result supports this report.**

**Proof A, Part I**
- Rebuilt (1.1) from the definition, with and without blank letters; also `w` empty, and the marked position being the first letter of `v`.
- Checked (2.1), (2.2), and (3.1) for `n = 1` and general `n`.
- Checked (3.2): `P_n` well defined in all three cases, `r_n` well defined at both kinds of glued ends, injective, onto.
- Checked (3.3), the criterion for local cut points, (4.1) including `n = 0`, (4.2), (5.1), and the `K_(3,3)` in (5.2).
- Checked both counterexamples `a = 1` and `b = 1`. For `b = 1`, `R_n` meets `R_m`, `n < m`, only for `m = n + 2`.

**Proof A, Part II**
- Rebuilt (7.1) from the recursion on the background page. The four types are complete and do not overlap, and every class has 60 elements.
- Checked (a), (b), (c), (8.1) with empty `v`, (8.2), (9.1), (9.2), (9.3), and Section 10.
- The group `G`, its non-amenability and the covering were taken as given.

**Proof B**
- (1.1). (1.2) in both cases, also when level `i` has no blank letter but level `i+1` has one.
- (2.1) for general `n`, and by hand for `(a,b) = (2,3)`, `p = 2`. Level 1: `t = 3/5`, sum `6/5`. Level 2: the crossing `yy', fy', ff', y''f'` has length `t^2 + t(1-t) + (1-t)^2 + t(1-t) = 1`, and the sum of squares is `36/25`. The visiting probabilities are `1/4, 1/6, 1/9, 1/6` on `4, 6, 9, 6` words, with sum of squares `25/36`. So upper and lower bound agree.
- (2.2), the Lemma line by line, the final contradiction, and Sections 5 and 6.
- All numbers in the table. For `(2,3)`: `D = 2.2692`. For `(2,1000)`: `D = 4.837`.

**Sources opened at the labels**
- arXiv:2610.19260v1: Proposition 2.13, Section 4, Proposition 4.8, Theorem 4.12, Theorem 1.3. The numbers are right. The definition of the modulus (functions on vertices, a finite symmetric set that contains the nucleus, "essential" = product of sections not in the nucleus) is the one used in (2.2). `S_1` is such a set. The comparison `2^(-p) c_(nk) <= M_p(n) <= c_(nk)` is correct.
- arXiv:2305.14545v4: Theorem 1.1 needs only "finitely generated, contracting, dimension < 2". The definition of `eta_p` and of the critical exponent, and Proposition 4.3 (valid for every `p > 0` with `eta_p < 1`), match their use. Both papers define the Ahlfors-regular conformal dimension in the same way.
- arXiv:2304.11232: Theorem 4.4 needs "contracting, faithful, finitely generated". It is used correctly for both groups.

**Not opened, so not confirmed:** Anderson 1958, arXiv:0710.1085 Theorem 2.1, *Self-similar groups* Corollary 3.5.3, Kapovich-Kleiner, arXiv:1011.0085, and all statements about searches. The theorem of Anderson as quoted is the form I know, and its hypotheses are all verified in the proof.

## Findings, proof and statement A

**A1. GAP (small, easy to close). Proof A, (9.1), line 122.** "The first letter from the right in which they differ ... is the letter `x` in type 3" is false in one case. For `i = 2` or `3` two different elements `q, q'` can give the same letter `k_(i-1)(q) x = k_(i-1)(q') x`. For example, `q` may fix the row of `x`. Then the first letter from the right in which the two words differ is `f`, not `x`. The conclusion survives. *Repair:* add "or, if these letters agree, the letter `f`, which has kind 2 or 3; this is impossible, as `x_1` has kind 0".

**A2. SMALL (missing reference). Proof A, lines 7 and 22.** "`S` contains the nucleus" and "the group is contracting" are used for `G(d; a, b)` but neither proved nor cited. They are (1.1) of proof B with `k = 1`, which does not use proof A, so there is no circle. `requires: []` should name that page, and for Part II the page of the covering.

**A3. SMALL (title says too much). Statement A, line 5.** "What the contracting groups that are not amenable look like: their limit spaces are books ... all of them are ... the Menger curve" speaks about all such groups. Proved is: the groups `G(d; a, b)` with `a, b >= 2`, and the one covering of degree 1500. `M` is not shown to be a book. The groups with periodic levels in statement B are not covered either. The page itself lists the general question as open (line 93). *Repair:* "the first contracting groups that are not amenable".

**A4. SMALL. Proof A, line 83 (the map to the plane).** It is checked that `h` respects the gluing, but not that `h` exists and is continuous. One step of the recursion need not contract: the factor is 1 where `t(z) = 1`. *Repair:* two steps contract uniformly, since `t(z) = 1` gives `t(zx) = 1/2`, and the product of the two factors is continuous and never 1. For blank letters `c_x` must be defined too. Only the pictures depend on this.

**A5. SMALL. Proof A, (9.3), line 126.** It uses that the tile `T_(xw)` is locally connected "by (c)", but (c) says this only for `M`. The same argument works inside each tile; say so in (c).

**A6. SMALL. Proof A, end of (1.1), line 22.** The converse gives `g_n = m(q)` only for `n >= |w| + 2`. For `n = |w| + 1` take `q`, for smaller `n` take 1.

**A7. SMALL (wording). Statement A, line 44, against proof A, line 36.** In the statement "E-end" and "A-end" are ends of the whole graph `Delta_n`; in the proof they are the two ends of each single edge. The free end of the edge `f` in `Delta_1` is an "A-end" in the first sense and an "E-end" in the second. One sentence would help. The proof also never says that the free E-ends of the words `u` and `u f` are the "new free ends" of the statement (this is immediate).

## Findings, proof and statement B

**B1. ERROR (small, in the statement only). Statement B, item 5, line 32.** "This is less than `D` if `2 <= a != b`" is false for `b = 1`, `a >= 2`: then `c = 1`, the critical exponent is 1 and `D = 1`, as the table also says. The proof (line 127) treats only `2 <= a < b`. *Repair:* "if `a != b` and both are at least 2".

**B2. GAP (true, not covered). Statement B, table, row "3, 3", line 40.** The critical exponent `2.584...` is given without condition, but item 5 needs an even permutation of order 2 that exchanges `Y` and `F`. For `d = 6` and `d = 7` there is none: three transpositions are odd, and there are no two blank letters to exchange. *Repair, which also removes the hypothesis from item 5:* order 2 is not needed. Let `q` be even, exchange a set `Y'` of `c` yes-letters with a set `F'` of `c` fresh letters, and take all other letters to letters of the same type. Let `h = q m(q)` and `h' = m(q) q`.
- `h^2` has at `x` the section `b_(q(x))(q) b_x(q)`. This is `h` for `x in Y'` and `h'` for `x in F'`.
- `h'^2` has the section `b_(q^2(x))(q) b_(q(x))(q)`. This is `h'` for `x in Y'` and `h` for `x in F'`.
- `q^2` preserves `Y'` and `F'`. So `h^(2^n)` has a section `h` or `h'` at `(2c)^n` words of length `n`, and neither is in `S`. The rest of the proof is unchanged.
- Such a `q` always exists for `d >= 5`. For even `c` take `c` transpositions. For odd `c >= 3` take one 4-cycle `(y f y' f')` and `c - 2` transpositions. For `c = 1` add a transposition of two letters of the same type; two such letters exist, since `d - 2 >= 3` letters of at most two types are left.

So the critical exponent is `1 + log2 min(a,b)` for all `a, b >= 1`, `d >= 5`.

**B3. GAP (true, not proved). Statement B, line 50.** "Here both can be computed ... for `a != b` they are different." The proof gives only `eta_p^p <= c 2^(1-p)`, and never compares it with `theta_p`. *Repair, for `p >= 1`:* the proof of Proposition 4.3 in arXiv:2305.14545v4 works for every number `L > eta_p^p`, not only below 1, and gives `(2c)^n <= C L^n 2^(np)`. So `eta_p^p = c 2^(1-p)`. For `a != b` and `p > 1` we have `a^(-s) + b^(-s) < 2 c^(-s)`, so `theta_p^p > c 2^(1-p) = eta_p^p`. This needs the sections from B2 or the hypothesis of item 5.

**B4. SMALL (notation). Proof B, Section 4.** `b` is a distance and `b_i`, `b_(i,x)` are a number and a section; `P` is a free product in (1.2) and a projection in Section 4; `A, B` are numbers here and `A_n` a set in Section 2. Nothing is wrong, but the Lemma is harder to read than necessary.

## Does each statement say more than is proved?

- **Statement A:** Theorems 1 and 2 are exactly what is proved. The title is too wide (A3).
- **Statement B:** items 1 to 4 are exactly what is proved. Item 5 needs B1, the table needs B2, line 50 needs B3. The sections "Why the same number decides both" and "Whoever walks from the left side" are explanations, and correct as such.

## Weakest point of each proof

- **A:** Section 9, the `K_(3,3)` inside a given tile of `M`. It depends on the exact list (7.1) and on exactly which tiles meet in which sets, and it is where I found the missing case A1. Beyond that, the final name of the space rests on Anderson's theorem, and Theorem 2 rests on the page of the covering.
- **B:** the exact value of the conformal dimension rests on Theorem 4.12 of a recent preprint, as the page says. I checked that the theorem says what is used, not its proof. The non-amenability does not depend on it: Section 4 uses only `prod (1/a_i + 1/b_i) < 1`. Inside the proof the most delicate step is (1.2) without blank letters; I found no gap there.
