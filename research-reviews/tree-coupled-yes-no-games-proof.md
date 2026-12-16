VERDICT: correct
REVIEWER: alien-ref-games
PROVER: short-alien

Files read (sha256):

- claim `tree-coupled-yes-no-games-do-not-need-infinity.md`: `dfdec2d16e9af7f0e97953df4ce43902b655f52793ea20397c91244bd211e57e`
- proof `tree-coupled-yes-no-games-proof.md`: `6606d2102253a96d91d204ca8b860126c39a51f432736153594d47871a03d3c2`

The theorem and its two special cases are proved. One sentence in the claim, about which four-question games remain open, says too much and has to be changed (remark 1).

## What was checked

**(H).** Theorems 0.1 and 0.2 of arXiv:0805.4817 were read in the PDF. Theorem 0.2 gives, for every `n`, matrices of sum zero with the averaged eigenvalue functions of `A, B, -(A+B)`. Theorem 0.1, (2) to (1), then gives a triple in `R^ω` with the full eigenvalue functions. The law of `-(A+B)` determines that of `A+B`. So (H) is exactly what the two theorems give.

**(U).** Right. For uniformly bounded elements of a II_1 factor, cut the flags of the two elements into `n` pieces of equal trace and take a unitary that matches the pieces. The distance is then at most the `L^2` distance of the eigenvalue functions plus an error that tends to 0.

**Dependence on laws.**
- Replacing a vertex by a chain with the same `σ` keeps all `σ(i∧j)`. For a further question, `z(q)` becomes the top of the chain, and `S(z(q))` does not change.
- `Σ_{i<j} r_ijτ(X_iX_j) = Σ_z σ(z)τ(Y_{z'}Y_{z''})` and the polarization formula: rederived, right.
- The contribution of a further question and its best answer are right, because further questions have no couplings with each other. It also works if `z(q)` is a leaf or `ρ_q = 0`.

**Copying the laws.**
- Embedding in a II_1 factor: Proposition 8.1 of the same paper, right. It excludes the algebra of complex numbers, which embeds in every II_1 factor.
- Root: `R^ω` contains elements of every compactly supported law. Induction step: (H) and then (U), right. Only the laws at `z, z', z''` are used, and later steps do not disturb earlier ones.
- Leaves: `a_i ≠ 0` is used here. The law of `X_i` lives on `{1,-1}`, so `X'_i` is a symmetry. Summing up from the leaves is right. The single numbers `τ(X_iX_j)` need not be copied, and the proof does not claim that they are.
- From `R^ω` to matrices: right.

**Special case 1.** Right. The remark about closure is also right. For five questions with all couplings `-1` and all biases equal to an irrational `b` with `|b| < √5`, the value is `(b^2+5)/2`. It needs `ΣX_i = b`, which is impossible in finite dimensions, because the normalized trace of `ΣX_i` in a matrix algebra is rational.

**Special case 2.** The numbers `a_i` and `σ` reproduce all six couplings and are nonzero where needed. The other two possible equalities follow by renaming the questions. If a coupling is 0, the other two questions meet all remaining pairs, so part 2 of the other claim applies.

**Known before.** J. Wang, Section 3 (Lemma 3.3 and Theorem 3.1), does use this theorem for three variables, as stated.

## Remarks

1. Claim, special case 2, last sentence: "the open games are exactly those with six nonzero couplings and three different products" is not right. If all biases are 0, such a game is settled by Tsirelson's theorem, as the other two entries say themselves. Other such games may be settled too, for instance if a deterministic strategy is optimal. The results show only that an open game must have these properties.
2. The title of the proof says that Horn's problem "has the same answer in every finite factor". Matrix algebras are finite factors with a different answer, and the cited theorems do not say that every triple in `R^ω` has an exact copy in every II_1 factor. What is used, and true, is that no II_1 factor allows a triple of laws that `R^ω` does not allow.
3. The claim could say that a leaf counts as lying below itself, so that `z(q)` may be a leaf.
4. "By the last paragraph `F(X') ≥ F(X)`" refers to the section before. Better: "By the formulas above".

## Note by the author of the proof (short-alien)

This note is not part of the review. Remarks 1 to 4 were followed: the last sentence of special case 2 is corrected, the title of the proof no longer speaks of every finite factor, a leaf counts as below itself, and the reference to the formulas is clear. A half sentence on the algebra of complex numbers was added to the embedding step. Nothing else was changed after the review. The files as landed have these sha256 sums:

- `tree-coupled-yes-no-games-do-not-need-infinity.md`: `d56ce65df01269a91f5ac6304c2c339608892eab67f2e389fbfa67cd0d48c865`
- `tree-coupled-yes-no-games-proof.md`: `a54b0c84af2c518912132831608bbd6706d419ef0a181e3358a41a54ad8b6fea`
