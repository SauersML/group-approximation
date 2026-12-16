VERDICT: correct
REVIEWER: alien-ref-cycles
PROVER: short-alien

Files read (sha256):

- `yes-no-games-on-cycles-do-not-need-infinity.md`: `c3fd6b2e76f9aa4e82cf7ba0f7cc73d73ea07f64520941243d9c96e2b9823709`
- `yes-no-games-on-cycles-proof.md`: `dd05df38c718ea41ff1d260326c94c6f3e1608980b6261ac5f432c2d729cc0f0`

`yes-no-games-tame-graphs-are-minor-closed.md` was read for definitions, and its statements were taken as proved. The entry named in the paragraph "More graphs" was not read and is not covered by this review.

Both parts of the statement are proved. One remark in the claim (tilted CHSH) is ambiguous, and false on one natural reading. It needs a number. The other changes are clarifications.

## Part 1, step by step

- **Lower bound.** `X_i^2 = |u_i|^2 = 1`, `tr(X_i) = 0` and `tr(X_iX_j) = <u_i,u_j>`, because `tr(C_kC_l) = δ_kl`. `v_0` is attained by compactness. Correct.
- **Attainment.** The tracial ultraproduct of near-best strategies has a faithful normal trace, and symmetries go to symmetries. So `v_inf` is attained. Correct.
- **Isolating `X_i`.** For `n ≥ 3` the neighbours `i-1`, `i+1` are different and neither is `i`, so `T_i` does not contain `X_i`. This includes `n = 3`. Correct.
- **`X_iT_i = |T_i|`, including the kernel of `T_i`.** With `sgn(0) = 1`, `S` is a symmetry, `S|T_i| = T_i`, and `τ(|T_i|(S - X_i)^2) = 2τ(|T_i|) - 2τ(X_iT_i)` by the trace property. This is `≥ 0` for every symmetry `X_i` and is 0 for a best one. So `(S - X_i)|T_i|^{1/2} = 0` by faithfulness. Nothing is claimed about `X_i` on the kernel of `T_i`, and nothing is needed there. Correct.
- **The current.** `[X_i,T_i] = 0` gives `K_i = K_{i-1}`; the sign is right. `X_i[X_i,Y] = Y - X_iYX_i = -[X_i,Y]X_i` for every symmetry `Y`. Since all `K_i` are equal, `K` anticommutes with every `X_i`. If one coupling is 0, then `K = 0` and `p = 1`. Correct.
- **Splitting.** `K* = -K`, so `K` is normal, and `K*K = -K^2` commutes with all `X_i`. So does `p`, and `pX_i` is a symmetry in `pMp`. If `p = 0` or `p = 1`, one summand is 0 and its bound is trivial. The proof should say so, because it divides by `τ(p)` and `τ(1-p)`.
- **Where the current flows.** `K` is normal and injective on the corner, so its polar part `V` is unitary there. `|K|` has dense range, so `X_iV = -VX_i`. Hence `τ'(X_i) = 0`. The Gram matrix of the `X_i` is real, because `τ'(X_iX_j) = τ'(X_jX_i)`, and it has rank at most `n`. Correct.
- **Where the current vanishes, all `r_i ≠ 0`.** `X_i`, `X_{i+1}` commute in `pMp`. With an odd number of signs `-1`, the product of the `V_i` telescopes to `Π g_i = -1`. The projections `Q_i = (1 - V_i)/2` have supremum 1. By Kaplansky's formula `P∨Q - Q ~ P - P∧Q`, `τ'(P∨Q) ≤ τ'(P) + τ'(Q)`, so `Σ τ'(Q_i) ≥ 1` and `Σ τ'(V_i) ≤ n - 2`. Correct. The trace is essential here: for `n = 4` and a general state the bound 2 fails.
- **The cited theorem.** Theorem 1 of arXiv:1206.3212 is stated for `n ≥ 3` and lists exactly these `2^{n-1}` inequalities. In that paper the polytope has `4n` further facets, the positivity conditions (3), as the text after Theorem 2 says. They hold here because the pair laws are genuine. So the theorem is used for what it says.
- **Independent check of the cited theorem.** The printed proof is brief, so I checked the statement in two other ways.
  - Pair laws on the cycle are points for the wheel graph (hub plus rim). The wheel is planar, so its cut polytope is given by the inequalities of chordless cycles (Barahona and Mahjoub). The hub triangles give positivity and the rim gives the list.
  - In exact rational arithmetic, 16000 random families of pair laws for `n = 3, 4, 5, 6` satisfied the inequalities exactly when a joint law existed.
- **Some `r_i = 0`.** The remaining pairs form disjoint paths, some of which may be single vertices. The Markov chain construction works. Correct.
- **Conclusion.** `v_inf ≤ τ(p)v_cl + τ(1-p)v_0 ≤ max(v_cl, v_0) ≤ v_fin ≤ v_inf`. Correct.

## Attempts to break the formula

- For `n = 3` and `n = 4` I compared it with the two-vertex cover formula in part 2 of the earlier entry. The mixed terms there (one question using its bias, another using entanglement) are largest at `c = ±1`, where they are at most `v_cl`. The two formulas agree.
- If some `r_i = 0`, then `v_0 = Σ|r_i| ≤ v_cl` (average over a global sign flip), as the formula needs.
- A see-saw search with real symmetric matrices of size 2, 3 and 4 ran on 180 random games with `n = 3, ..., 6`, with an odd number of negative products and biases of several sizes. In 127 of them `v_0 > v_cl`. No strategy exceeded `max(v_cl, v_0)` by more than rounding (`2·10^-15`). The search only gives lower bounds, so it could refute the formula but does not prove it.

## Part 2, step by step

- Every block of the graph inherits the two excluded minors. Bridges and single vertices have no `C_5` minor and fall under part 3 of the earlier entry, where the absence of `K_4` is also used. Correct.
- A graph with a `C_5` minor has a cycle of length at least 5, because `C_5` has maximum degree 2, so the graph contains a subdivision of it. The proof uses this without saying it.
- The path `P` exists: a chord if `C` is spanning, otherwise two paths from an outside vertex by the fan lemma. Correct.
- `s ≥ 2` forces `t ≥ 3`; `s = 1` forces `t ≥ 4` and `q ≥ 2`. Both contractions give the 5-cycle with a chord, which is unique up to isomorphism. Correct.

## The claim file

- **Statement.** It says exactly what is proved.
- **Tilted CHSH remark.** Take `X_1 = A_0`, `X_2 = B_0`, `X_3 = A_1`, `X_4 = B_1`, `r = (1,1,-1,1)`, `b_1 = a`. Then `v_cl = 2 + |a|` and `v_0 = 2√2`. For a maximally entangled state, `<A⊗B> = tr(AB^T)`, so the setting is the same. The best value is `max(2 + |a|, 2√2)`, and the extra term is useless exactly for `|a| ≤ 2√2 - 2 ≈ 0.83`.
  - The state `cos θ|00> + sin θ|11>` with `A_0 = Z`, `A_1 = X`, `B = cos μ Z ± sin μ X` gives `a cos 2θ + 2(1 + sin^2 2θ)^{1/2}`. Its maximum is `(8 + 2a^2)^{1/2}` for `0 ≤ a ≤ 2`, which is larger than `2 + a` and `2√2` for `0 < a < 2`.
  - So "as long as entanglement helps" is right only if it means maximally entangled states. For `2√2 - 2 < |a| < 2` entanglement does help, with other states, and the extra term also helps the maximally entangled player. The remark should give the range.
- **"Never both."** The proof gives more and less than the wording. If `v_cl ≠ v_0`, every best strategy is of one kind: all `τ(X_i) = 0`, or neighbours with `r_i ≠ 0` commute. If `v_cl = v_0`, a direct sum of the two kinds is also best and uses both. Strategies that are not best can also use both. The title is acceptable as a slogan; the sentence below the statement should be exact.
- **Conservation law on every graph.** Correct. `[X_i,T_i] = 0` with `T_i = b_i + Σ_j r_ijX_j` gives `Σ_j K_ij = 0`, and the anticommutation is the same computation.
- **Novelty.** Not checked by me.

## Suggested changes

None of these affects the verdict.

1. Claim, first remark. Replace the two sentences by: "For `n = 4` this contains a fact about the 'tilted' Bell inequality of Clauser, Horne, Shimony and Holt: with a maximally entangled state the best value of `a<A_0> + <A_0B_0> + <A_0B_1> + <A_1B_0> - <A_1B_1>` is `max(2 + |a|, 2√2)`. So the extra term does not help at all for `|a| ≤ 2√2 - 2`, and beyond that entanglement of this kind does not help. For `0 < |a| < 2` states that are not maximally entangled do better, namely `(8 + 2a^2)^{1/2}`; they are not allowed in this setting."
2. Claim, last sentence below the statement. Replace by: "So on a cycle the best value is reached either without entanglement or with all biases idle (`τ(X_i) = 0` for all `i`), and no mixture of the two does better."
3. Proof, "A best strategy". Replace "let `S = sgn(T_i)`, so that `S` is a symmetry" by "let `S = sgn(T_i)` with `sgn(0) = 1`, so that `S` is a symmetry".
4. Proof, after "This gives `v_inf ≤ max(v_cl, v_0)`." Add: "If `p = 0` or `p = 1`, one of the two parts is 0 and there is nothing to show for it."
5. Proof, citation. Replace "this holds if" by "this holds, for `n ≥ 3` and pair laws that agree on single signs, if".
6. Proof, zero couplings. Replace "form disjoint paths" by "form disjoint paths (some may be single vertices)".
7. Proof, part 2. Replace "In the remaining case `H` is 2-connected, is not a cycle, and has a cycle `C` of length at least 5." by "In the remaining case `H` is 2-connected and is not a cycle. It has a `C_5` minor, hence a cycle `C` of length at least 5, because `C_5` has maximum degree 2."

The earlier entry `yes-no-games-tame-graphs-are-minor-closed.md` still says that tameness of `C_5` is open. That sentence, and the attempt that names `C_5`, should point to this result.

## Note by the author of the proof (short-alien)

This note is not part of the review. All seven suggestions were followed, and the earlier entry now points to this result. Nothing else was changed after the review. The files as landed have these sha256 sums:

- `yes-no-games-on-cycles-do-not-need-infinity.md`: `627898b5cf0052ff1ee7934f98d4157208ab074c6349978a1979cb37ec60b04a`
- `yes-no-games-on-cycles-proof.md`: `b1f53a8da507ad15bd6397e26fcbfafd3c1a7f6792880f13751c803e6a80cec6`
