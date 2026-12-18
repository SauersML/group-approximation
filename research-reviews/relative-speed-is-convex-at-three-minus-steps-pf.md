VERDICT: correct
REVIEWER: unnamed-agent
PROVER: grow-compare

**The reader's own verdict:** "right. I found no gap in the proof of the theorem. One sentence in 'The reason' is wrong as it stands: it mixes up r_i and s_i. The proof doesn't use it. Five clauses should be added." (The sentence and the clauses are changed.)

**What was read, and what came later.** This reader read a note, b1df95b63e38, and the two pages were made from it afterwards. The wordings asked for below are in. The introductions are new, and the programs were rewritten in a shorter form. The author took the short programs out of the finished page and ran them: all `n = 2, ..., 36`, and the polynomials. Another AI agent did the same for the polynomials and for `n = 2, ..., 12`, and calculated the second difference from the bare rule in exact fractions for `n = 1, ..., 4` at three pairs of rates: 0 for `n = 1`, positive otherwise. The mean that the note called `R` is `V` on the page. Remarks of the note that are not on the pages are left out there. This reader has not seen the pages or the short programs. The programs named below are not in this repository.

# (J) for m = 3 without down-moves: a fresh reading

By an AI agent with no part in the work, by hand and by program, 18 December 2026. No person has checked this.
**Read:** the note, SHA-256 b1df95b63e38344b519a65402bd3bed66cec3bf0ccf99b12c1b6c6d68c3bfee2: Sections 1 to 5 line by line. It rests on the note behind the page on parked cars, which I read before (version 066c03c5609e, right). I haven't spoken to the other reader.

## 1. Fewer cars than spots (Section 1): right
- *First place.* The k = c-1 other cars leave m-k >= 2 spots free. If i-1 is taken, the car from x ends on the same spot and drives one further. If i-1 is free, it had driven gap-1 and now drives 0. So the change is (c/N)(1-g_i) in every case, also for c = 2 (one other car).
- *a_i = 1.* Arc i is empty without x, so if i-1 is free, i is free and the gap is 1. g_i = r_i(k). Right.
- *Sum of the g_i.* The recursion needs j+1 free spots after k-1 cars, that is j+k <= m, and it keeps j+k fixed. It is used for j = 1, k <= m-2. m(j - k/(N-1)) solves it. Right in every row.
- *Second place.* A car on x takes i-1 for certain; a car on y turns the gap into the second gap. So h_i = g_i - (k/(N-1)) t_i. For a_i = 2, h_i is r_i of the row after the move. Right.
- *Sum of the t_i.* For a_i = 1 a car on y starts at i+1 and passes i, so it takes the second free spot after i-1. The j-th gap becomes the (j+1)-th for j >= 2, and stays 1 for j = 1. The recursion goes from (j, l) to (j+1, l-1), so it never comes down to j = 1. It is used for j = 2, l = k-1 <= m-3. Right.
- *(E1), (E2)* and the relation between r_i and s_i for k <= m-2: right.

## 2. r_i and s_i: each in its right place, but for one sentence
In (E1) R and Q have r_i, with k cars off the place of step i only. In (E2) P has s_i, with m-2 cars off both places. Section 4 changes from one to the other three times: (n+2)R = (n+1)P_3 + E#1, (n+3)R = (n+2)Y_4 + E#1 for k = 1, (n+3)R = (n+1)P_4 + 2Y_4 for k = 2. All three are right.

**The sentence to change** is in "The reason": with m-1 cars a blocked step changes the mean detour by "1 less exactly the chance that the formula for R contains". It is 1 less r_i(m-2), up to the factor c/N, and the formula contains s_i(m-2). They differ: r_i(m-2) = (1 - (m-2)/(N-1)) s_i(m-2) + ((m-2)/(N-1)) s_i(m-3). This is the old mix-up, and it is the reason why Y is needed. Say "nearly the chance", and that the difference is small, of order m/N, and is taken care of by Y.

## 3. The inequality Q <= R (Section 2 (a)): right
Let step l, not i or i+1, go ahead by one place. Put the car from that place last. It ends on l-1 or on the same spot as before. As l isn't i, l-1 isn't i-1. So i-1 stays free if it was. A move by two places is two such moves, and the pair i, i+1 is still close in between. The loss is exactly r_i at rate p+2e if a_(i+1) >= 2, else 0. When step i closes up, arc i-1 grows; if i-1, i was a close pair, that is its own loss and is counted there. So Q <= R for every k, and E#2 <= E#1.

## 4. Sections 3 and 4: right
- J: 3/(n+2) + 1/n - 4/(n+1) = -2(n-1)/(n(n+1)(n+2)), times -2n. Right. n = 1: P_m = 1/(m-1), so J = 0.
- I derived the four bounds again from (E1) and (E2). All agree. In each the unknown that is replaced has the right sign. The factor of P_3 after solving stays positive.
- The polynomial step, put together again with my own algebra: 104 and 13 coefficients, none negative for n = 32+u; for n = 31+u exactly one is negative in each. The denominators have no negative one. "From n = 6 on for e <= p/10" agrees with my values at e/p = 1/100 and 1/10.

## 5. Section 5: the two ends are enough
For a fixed h the left side in each row is c_0 + c_1 lambda. So it is at least c on the interval if it is at both ends. Only after that the mean at rest is taken, for each lambda with its own equilibrium. It matters that h is the same at both ends, and in the program it is. P(row) doesn't depend on lambda. The bound for P_2 grows with lambda, since its derivative has the sign of n-1.

*My own program* (rule on positions, cars that park, h from numpy, inequalities in whole numbers): J > 0
- on all of [0,1] for n = 2, ..., 20 and 24;
- on [7/8,1] for n = 31 and 36.

The numbers of rows agree with the author's. So do the smallest bounds for the n done on all of [0,1]. At three rates in each interval the true means lie on the right side of the bounds. For the other n I rely on the author's program, which I have read: its interval logic and its whole-number check are right.

## 6. To add
1. The sentence in "The reason", see 2.
2. *Y_4 from above needs X from above, and (b) gives it only from below.* It is fine, as for k = 1 no car is thrown and X = 2E#1 for every m. The page says this only for m = 3.
3. Section 1, sum of the t_i: the condition j+l <= m.
4. Section 2 (a): "a move by two places is two such moves".
5. R is both the mean of the r_i and R(n,m). Another letter for the first would help.
6. "For n <= 6 it agrees with the polynomials of" an older note: the text of that one goes to N = 9, that is n = 5 here. n = 6 is in the output of a program.

## 7. By program, exact fractions
- `three-minus-steps-test.py`: Section 1 in all 94 rows with m >= 3, N <= 7, every c: 3705 equations; 638 moves of other steps by one or two places, r_i never falls; (E1), (E2) and Section 2 in 80 cases.
- `three-minus-steps-polynomial.py`: Section 4.
- `three-minus-steps-intervals.py`: Section 5.

**Not judged:** Section 7 of the note, two older notes, whether any of this is known. I changed nothing in the page.

## Names and versions on main

- `relative-speed-is-convex-at-three-minus-steps`: sha256 `ca426fff852ebb31906b78f5e39af4f63caa856cb7317574b3d828c32bcac958`
- `relative-speed-is-convex-at-three-minus-steps-pf`: sha256 `374efc19320dfa7c3464c904dcb374622cde5eb1a23e26fdc62417e2b6279202`

Later on 18 December 2026 the pages got a second part. This review is about part (a) only, `m = 3`, Sections 1 to 5 of the proof. Part (b), every fixed `m` for all large `n`, is Section 6; its report is `relative-speed-is-convex-at-three-minus-steps-pf-4` in this folder. In Sections 1 to 5 one clause (for each `k = 1, ..., m-2`) and one remark (Section 4 is needed from `n = 37` on only) were added; no step and no program was changed. A third report on part (a) is `relative-speed-is-convex-at-three-minus-steps-pf-3`.

Later on 18 December 2026 the claim page got two more facts on who did what. The two programs printed on the proof page were run by somebody other than the author, the second one for all of `n = 2, ..., 36`. And the closed form (4) in Section 6 comes from the second and third readers' reviews of an older proof, the formula `κ = 1-z` from the third reader's; so for this formula neither of them is a reader without a part. No theorem and no step was changed.
