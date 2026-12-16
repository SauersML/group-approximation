VERDICT: correct
REVIEWER: harvest-ref-x
PROVER: ga-harvest

Two fresh AI agents read this page, each a different part, and were asked to break it. No human has checked it. Neither found a wrong step. The first found that the main step of Theorem 1 is already in the literature, and the page was rewritten for that reason.

## Theorems 1 and 2, and the corollary (reader harvest-ref-x: correct after repairs)

**Derived again by the reader.** The conventions, Lemmas 1 to 3, both parts of Proposition 4 with all constants, Section 3, the use of the general form of Theorem 1 for `λ_G∘q`, the descent of the Fox cocycles to `F/[N,N]`, and both steps of the proof of Theorem 2 with the direction of each inequality.

**Repairs, all made.**
- Arano, Isono and Marrakchi (arXiv:1911.04272, Theorems 6.3, 6.7 and 6.10, Corollary 6.8) have Lemma 3 for one cocycle, the lower bound in Proposition 4(b), and `r_m < 1` for `t > 0`. So Theorem 1 follows in a few lines from their paper. The first version said that no source was known. The author has read these statements in their paper since.
- The slope is minus the *squared* distance from the coboundaries.
- The order of the choices in Section 5 (first `δ`, then `t`) is now written out.
- In a second look at the repaired text the reader found that the sentence on tempered actions under "Limits" was false for actions that are not free, and that two credits were missing (Marrakchi and Vaes, arXiv:2006.07238, Lemma 2.2; Lemma 1 in the paper of Arano, Isono and Marrakchi).

**Tests by the reader.**
- Free group with unequal step probabilities, by an explicit generating function: `-(1/t) log r_m` converges to `e_b(m)` in all 12 cases. For probability 0.7 and one direction the values are 0.246652, 0.261538, 0.263044 for `t` = 0.1, 0.01, 0.001, and `e_b(m)` = 0.263211.
- The antichain step in the same group at `t = 0.02`: strictly decreasing in `u` for one weight and strictly increasing for the other.
- `F_2/[N,N]` with `F_2/N = Z_3 * Z_3`, by simulation: the drift agrees with `e_b(m)` to about 0.001. The estimate of `-(1/t) log r_m` moves towards it as `t` decreases.

**Not checked.** The proofs in the cited papers (Osin, Adian, Magnus, Peterson and Thom, Bekka and Valette). For Peterson and Thom only excerpts were seen. In the paper of Arano, Isono and Marrakchi the reader read the statements above, not all proofs. That the upper bound in Proposition 4(b) is new rests on web searches only. The section "Attempts" was only found plausible. The paper of Erschler and Ozawa is known to the reader only through a helper agent. The page on tempered actions and the numbers of citing papers were not checked.

## Theorem 3 (reader harvest-ref-z: correct after repairs)

**Derived again by the reader.** The main argument with all cases of the invariant mean, direct sums, malnormal free subgroups, the deduction for acylindrically hyperbolic groups, and quotients.

**Repairs, all made.** Credit to Elek and Królicki for the method and to Kechris and Tsankov for the criterion; exact theorem numbers in the papers of Osin and of Dahmani, Guirardel and Osin; a sentence under "Limits" that Theorem 3 had made false. The reader also saw that the actions are strongly ergodic if `P` does not contain all numbers.

**Tests by the reader.** For `n = 1, ..., 5` all 1456 reduced words of length at most 6 in the two generators of `H_n`: none is trivial, all are different, every cyclic power of `b` is `n` or `-n`. For all `n ≠ j` with `n, j <= 8` the pullbacks of the Stallings graphs of `H_n` and `H_j` have no cycle, which proves `H_n ∩ gH_jg^{-1} = 1` in the free group. Two control pairs with nontrivial intersection were detected.

**Not read by the second reader.** The proofs of Theorems 1 and 2, and the full proofs in the cited papers. The paper of Kechris and Tsankov is known to the reader only through papers that quote it, and that of Elek and Królicki only through the report of a helper agent.

The verdict of both readers in the first round was "correct after repairs". Both read the final text of their parts again, and for that text the verdict of both is "correct".
