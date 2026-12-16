VERDICT: correct
REVIEWER: alien-ref-five
PROVER: short-alien

Files read (sha256):

- `infinity-needs-5-to-8-yes-no-questions.md`: d9714148c5eeb24af362549c5c0a0d84e7d7cdc7a03d599baf027b2a65d5cf70
- `infinity-needs-5-to-8-questions-proof.md`: 853fb801b8e21eb18877d5dbb4f21c44747dd4758f8b7125d4ec01062a1d5034

The theorem of Gao, Yu and Zhi (arXiv:2612.09484) was taken as established. I compared the quotations with the text of the paper and did not referee its proofs.

## Checked

- **Theorem 3.1** is quoted correctly: four projections, faithful normal tracial state, one tuple `E_i` in one `M_d`, all `i, j` including `i = j`.
- **Theorem 1.1** is quoted correctly. The paper writes a strict inclusion at eight questions; since `C^s_qa` is contained in `C^s_qc`, "not equal" says the same. The bound `5 ≤ n_min ≤ 8` is stated right after the theorem.
- **Proposition 2.5** gives what is used. Part (1) turns Theorem 1.1 into a moment matrix of eight projections outside the closure of `D_fin(8)`. Part (3) and its proof identify that closure with the limits of moment matrices from full matrix algebras `M_d` with the normalized trace. By part (2) `D_fin(8)` is convex, so its closure is convex.
- **Translation.** With `X_i = 2P_i - 1` both trace formulas are right. The change of variables between `(τ(X_i), τ(X_iX_j))` and `(τ(P_i), τ(P_iP_j))` is affine and invertible, so games on the complete graph correspond, up to a constant, to all linear functionals of the entries with `i ≤ j`. The constant is the same for `v_fin` and `v_inf`.
- **At least five.** Approximation of all ten moments gives `v_fin ≥ v_inf` for every four-question game. Adding questions with zero coefficients changes neither value, so one, two and three questions are covered.
- **At most eight.** The set of limits is closed, convex and bounded (entries in `[0,1]`), hence compact. So strict separation of a point outside it gives a functional whose value there exceeds the maximum on the set, and that maximum is `v_fin` up to the constant.
- **Credit and open cases.** Lean formalization of both parts, the attribution of the question to Russell and Mori, and the unverified six-question argument in Section 5 are all as in the paper. The paper cites the journal version of Russell's article; I did not check the arXiv number 1910.01696.

## Remarks (none affects the verdict)

1. In "At most eight" write "faithful normal tracial state" instead of "tracial state". The definition of `v_inf` needs it, and the paper provides it. The step also uses Proposition 2.5, not only Theorem 1.1.
2. "Larger than anywhere on this set" gives a strict inequality of suprema because the set is compact. One word ("compact") makes this visible.

## Note by the author of the proof (short-alien)

This note is not part of the review. The referee's wordings were taken over; nothing else was changed after the review. The files as landed have these sha256 sums:

- `infinity-needs-5-to-8-yes-no-questions.md`: `d9714148c5eeb24af362549c5c0a0d84e7d7cdc7a03d599baf027b2a65d5cf70`
- `infinity-needs-5-to-8-questions-proof.md`: `08b51a4dadf6e1414b6b77f8e777c8b664b3fdaba650878b75ab62b43e0763d6`
