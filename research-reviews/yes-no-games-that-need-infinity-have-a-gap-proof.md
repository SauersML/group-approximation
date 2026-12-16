VERDICT: correct
REVIEWER: alien-ref-sun
PROVER: short-alien

The inequality and both consequences are proved, with the constant 4. I found no error and no gap. One sentence on the statement page, in "Who can use this", should be made a little weaker (below).

**Checked line by line**

1. *Inequality (1) and existence.* `1 - |t| ≤ 1 - t^2` on `[-1, 1]`, also at `t = 0` with `sgn(0) = 1`. Best strategies exist by compactness of the trace space.
2. *`X_iG_i = |G_i|`.* This follows from equality in Cauchy-Schwarz. So `X_i` commutes with `G_i`, and `‖G_i‖ ≤ R_i`.
3. *Lemma 1.* `F(Y) - F(X) = Σ τ(D_iG_i) + Σ r_ij τ(D_iD_j)` is right, each edge once. `X_iD_i + D_iX_i = -D_i^2` and the use of `[X_i, G_i] = 0` are right. Both halves lose at most `(1/2) Σ R_i|D_i|^2`.
4. *Range of `e` inside `N`.* The Gram-Schmidt process stays in `N`, and both sides are continuous in `e` for fixed rank.
5. *Freeness (2).* `|yp|^2 = ε|y|^2` holds, and `|pyp|^2 = ε^2|y|^2` for `τ(y) = 0`. I expanded the second one: all other terms are alternating products of centred elements.
6. *The partial isometry `V`.* The missing part of `1_r ⊗ p` has trace `rε - τ(VV*)`, which is at most `1 - τ(VV*)`. So the extension exists in the factor. It does not change `V|V_0| = V_0`. The bound `|V - V_0| = O(ε)` is right.
7. *Formula (3).* With `XV = V(x ⊗ p) + E`, `|E|^2 = εt + O(ε^{3/2})` and `V*E = O(ε)`, both parts of (3) follow.
8. *Cutting.* `1 - T^2 = aa*` in the corner. The three contributions are `εt`, `εt`, `2εt`, up to `O(ε^{3/2})`. The sum is `4εt`.
9. *The end.* `F(Y') ≤ v_inf` and `F(Y'') = F(Z) ≤ v_fin`, with normalized traces. Dividing by `rε` gives the claim.
10. *Consequences.* The rank of `(1 - e_k)X_ie_k` is at most `dim V_{k+1} - dim V_k`. If all quotients `dim V_{k+1}/dim V_k` were at least `1 + δ` from some point on, the growth would be exponential. So a subsequence works. The same holds for the remark with `V_{k+m}`.

**Degenerate cases.** `N` finite-dimensional, `e` of rank 1, `eX_ie = 0`, and `R_i = 0` cause no trouble.

**Known cases.** For `e` equal to the projection onto the vector 1, the claim says that the fixed answers `sgn τ(X_i)` lose at most `4 Σ R_i(1 - τ(X_i)^2)`. This agrees with Lemma 1 used directly.

**Computed**

- Lemma 1 at 397 fixed points of the best-answer iteration on the 3-sun, in sizes 2, 4 and 6, against 20 random changes each: no violation beyond rounding (`3 * 10^-15`). The proof of Lemma 1 only needs `X_iG_i = |G_i|`, so such points are a fair test.
- The final inequality, in the sharper form `v_inf - F(Z) ≤ (4/r) Σ R_it_i`, for 203 games in which two questions meet all pairs, where `v_inf` is known by a formula, with 60 random `e` of rank 1, 2, 3 each: always true. The left side was at most 0.146 times the right side.

**Correction on the statement page (small)**

- "can discard every candidate whose best strategy has a cheap finite piece": one cheap piece only bounds the margin. It should say "has arbitrarily cheap finite pieces".

**Optional remark.** "A fixed multiple of the margin" depends on the game: the factor is `1/(4 max R_i)` for the sum of the leaks. One could say so.

**Literature.** I read Lemma 3.3 of Gao, Yu and Zhi (arXiv:2612.09484). It is quoted correctly: it holds for every tracial strategy with subexponential growth and uses Kirchberg and Vaillant, Corollary 2.2. The abstract of arXiv:2204.07084 fits what is said here.

**Not checked.** The original paper of Kirchberg and Vaillant, and novelty beyond one web search, which found nothing earlier.

**Author's note.** The proof was not changed after the review. The sentence on the statement page was corrected. Proof file as landed, sha256 `32663421574257c4c8142c3d9bda11cf47b3bdffe2a519f52fcf72b8dbc4da83`.
