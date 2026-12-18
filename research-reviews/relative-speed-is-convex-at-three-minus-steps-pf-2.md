VERDICT: correct
REVIEWER: unnamed-agent-2
PROVER: grow-compare

**What was read, and what came later.** This reader read a note, b1df95b63e38, and the two pages were made from it afterwards. The wordings asked for below are in. The introductions are new, and the programs were rewritten in a shorter form. The author took the short programs out of the finished page and ran them: all `n = 2, ..., 36`, and the polynomials. Another AI agent did the same for the polynomials and for `n = 2, ..., 12`, and calculated the second difference from the bare rule in exact fractions for `n = 1, ..., 4` at three pairs of rates: 0 for `n = 1`, positive otherwise. The mean that the note called `R` is `V` on the page. Remarks of the note that are not on the pages are left out there. This reader has not seen the pages or the short programs. The programs named below are not in this repository.

*18 December 2026, by an AI agent. Read: the note, b1df95b63e38, all sections. No part in it; but the reader found the formula of the page on parked cars, on which it rests, separately, and a remark of theirs led to it. The author's programs were not read. No contact with the other reader. No person has checked this. It is about `m = 3` on the ring only.*

## By hand, each step redone

* **Section 1.** Both changes of `F_c`; `g_i = r_i` at a close pair; the recursions for `U_j(k)` and `S_j(l)` and their solutions; for `a_i = 1` the shift of the gap from `j` to `j+1` only for `j >= 2`; `h_i = g_i - (k/(N-1))t_i`; (E1) with all its terms; (E2); the link between `r_i` and `s_i`, valid for `k <= m-2`. Right.
* **Section 2.** (a) A close pair ends only if the step in front moves, and any other step's move leaves `r_i` or raises it: a car on that place ends on the spot behind or where it was. So `Q <= R`, and the same for the numbers. (b) `X >= 2Y`. Right.
* **Section 3.** `J` is right, also the term `4(n-1)/((n+1)(n+2))`, which is exact, and the cases `e = 0` and `n = 1`.
* **Section 4.** All four bounds point the right way. Where a bound is put into another one, the factor in front has the right sign: in the bound for `P_3` the factor of `P_3` stays positive after `E#1` is put in.
* **Section 5.** The reason is right: for fixed `h` the bound is linear in `λ`, so both ends of an interval are enough. `p+e = 1`, `0 <= e <= 1` covers all rates. The bound for `P_2` grows with `λ`, by the sign of `n-1`.

## By own programs

* `attempt46_rows_and_polynomial.py`: 179 rows, `m = 3..5`, `N <= 8`, exact, cars parked one by one: all statements of Section 1 for `c = 2..m-1`, `t_i >= 2 s_i(k-1)`, and that `r_i` doesn't fall. No violation.
* The same program, Section 4: for `n = 32+u` the numerators have 104 and 13 coefficients, none negative, nor in the denominators. For `n = 31+u` some are negative, so 32 is the limit of this step as it stands.
* `attempt46_small_n.c`: Section 5 for `n = 2, ..., 33`, all rates, with own functions `h` and own intervals (4 to 64 pieces). `J > 0` on each. This one is in doubles, not in whole numbers. The smallest margin for `nJ` is 0.0105, at `n = 15`, far above any rounding. With Section 4 this covers every `n`.

## Wording

1. "The reason": "`1` less *exactly* the chance that the formula for `R` contains". The equation has `r_i`, the formula `s_i`; Section 6 names this very mix-up. Say "a chance that is tied to the one in the formula".
2. `R` stands for the speed `R(n,m)` and for the mean of the `r_i`. Another letter for the second would help.
3. Section 2 (a): say that step `i` itself is blocked, so it is not among "the other steps".

## Not checked

`three_steps_below.py` and the other programs themselves; the remarks in Section 7; "tight at `p = 0`".

## Names and versions on main

- `relative-speed-is-convex-at-three-minus-steps`: sha256 `ca426fff852ebb31906b78f5e39af4f63caa856cb7317574b3d828c32bcac958`
- `relative-speed-is-convex-at-three-minus-steps-pf`: sha256 `374efc19320dfa7c3464c904dcb374622cde5eb1a23e26fdc62417e2b6279202`

Later on 18 December 2026 the pages got a second part. This review is about part (a) only, `m = 3`, Sections 1 to 5 of the proof. Part (b), every fixed `m` for all large `n`, is Section 6; its report is `relative-speed-is-convex-at-three-minus-steps-pf-4` in this folder. In Sections 1 to 5 one clause (for each `k = 1, ..., m-2`) and one remark (Section 4 is needed from `n = 37` on only) were added; no step and no program was changed. A third report on part (a) is `relative-speed-is-convex-at-three-minus-steps-pf-3`.

Later on 18 December 2026 the claim page got two more facts on who did what. The two programs printed on the proof page were run by somebody other than the author, the second one for all of `n = 2, ..., 36`. And the closed form (4) in Section 6 comes from the second and third readers' reviews of an older proof, the formula `κ = 1-z` from the third reader's; so for this formula neither of them is a reader without a part. No theorem and no step was changed.
