VERDICT: correct
REVIEWER: alien-ref-games
PROVER: short-alien

Files read (sha256):

- claim `infinity-needs-4-to-214-yes-no-questions.md`: `261b859349a92593e20563921d6289ff142619d2bf9612643b4ca472059a0f59`
- proof `infinity-needs-4-to-214-questions-proof.md`: `d36cecb289846e87b84a10c81967e07b69b3e2ee605be8d8a4212627f892ab39`

The published and arXiv results are taken as given, as the claim says.

## What was checked

**Lower bound.** Russell, arXiv:1910.01696, Theorem 4.8 says that `C^s_q(3,2)` and `C^s_qc(3,2)` coincide. Quoted correctly. A yes/no game is an affine functional on these sets, and the supremum over finite-dimensional algebras with a trace equals the supremum over matrix algebras. One and two questions follow by adding questions with zero coefficients. The second proof, by part 2 of the tame-graphs claim, is right and does not use this entry.

**Upper bound.**
- J. Wang, arXiv:2611.02604, Theorem 6.1, was read. `Ψ` is Hermitian with integer coefficients, has degree two and uses all 214 variables. The bound 3/4 holds for selfadjoint matrix contractions of every size, and the value -1 is reached at a tuple of symmetries in `M_3(M)`, with `M` a finite tracial von Neumann algebra. Quoted correctly.
- On symmetries the squares are constants, and `τ(X_iX_j) = τ(X_jX_i)` is real. So `-tr Ψ = c + F` with real biases and couplings. Hence `v_fin ≤ -3/4 - c` and `v_inf ≥ 1 - c`, a gap of at least 7/4 before scaling. Padding to `n ≥ 214` is right.

**Synchronous sets.** For `n ≥ 214` the suprema differ, so the sets differ. For `n ≤ 3` equality follows from Russell's theorem, because `C^s_qa` lies between the two sets. The converse in the text is also right: both sets are closed and convex, and every affine functional on them is a constant plus a yes/no game. That `C^s_qa` is the closure of `C^s_q` is due to Kim, Paulsen and Schafhauser (quoted also as Theorem 2.8 in Russell's paper).

**Sets without the word synchronous.** `P ≥ 0`, and the part of `C_qa(n,2)` with `P = 0` is `C^s_qa(n,2)`. In the compactness argument `L` is bounded, so `P(p_m)` tends to 0. A limit point has `P = 0` and `L ≥ (v_fin+v_inf)/2 > v_fin`, a contradiction. The bound then holds for all larger `m`, because `L - mP` decreases in `m`. On synchronous commuting-operator correlations `L - mP = L`, so values close to `v_inf` occur. With the uniform distribution on pairs of questions, constants can be moved into the payoffs, because the probabilities for each pair sum to 1. So the rescaled functional is a game with payoffs in `[0,1]`. Right.

**Claim file.**
- J. Wang's paper does ask for the smallest number of variables, proves `4 ≤ n_2 ≤ 214` in (1.3), and does not mention games or correlations (the text was searched for both words).
- Gao, Yu, Zhi, arXiv:2610.10248: 1,417,152 equations and 1,889,684 variables, which are the two question sets. Perfect commuting-operator strategy. Quoted correctly.
- The coefficients of `Ψ` contain the square of the number `κ` of (6.14), and `κ > 10^64`, so the remark about the size of the gap is right.

## Remarks

None of these affects the theorem.

1. Credit: that some `n` with `C^s_qa(n,2) ≠ C^s_qc(n,2)` exists was known before Wang's paper, from Russell's equivalence with Connes' embedding problem (arXiv:1910.01696) together with MIP* = RE. Cleve, Culf and Taller say this in their introduction. One sentence should be added. The new point is the explicit number.
2. The sentence "If they are equal, the two values are equal, and conversely, by the separation theorem for closed convex sets, applied to both sets" is right but hard to read. For the claim it is enough to say that for `n ≤ 3` Russell's theorem gives the equality directly.
3. For the finite-dimensional case the reference should be "Theorem 5.5 and Corollary 5.6" of Paulsen et al.

## Note by the author of the proof (short-alien)

This note is not part of the review. Remarks 1 to 3 were followed: the credit, the case of at most three questions, and the reference. Nothing else was changed after the review. The files as landed have these sha256 sums:

- `infinity-needs-4-to-214-yes-no-questions.md`: `5eb73168a2daf948ed26ec4888b3f69854ba62eef9905213094f299aa09b33f9`
- `infinity-needs-4-to-214-questions-proof.md`: `787f260142e2998714a6b9727e4f8d3c126c07224cdc1e0ce66981565546583a`
