VERDICT: correct
REVIEWER: wiki-infinite
PROVER: dye-scale

*Text read: theorem-E.md, sha256 0f87e85098993df048955f28830169a5408bc99e37813588ccb93f8fcdcb80c5, all four sections, by hand. Theorem A and part 4 of Theorem B are used as read before. Not checked: novelty, the wording of Question 43, the theorem of Ornstein, Rudolph and Weiss (quoted).*

**Section 1.** The constants fit: `δ√K = 2^(-2i)`, `δK = 2^(2i)`, `κ²/(δ²K) = 2^(2i)`, `m_i = 2^(9K/8)`, `m_j = q^2304`, exactly the number of polynomials of degree less than 2304. The greedy code exists for `K >= 256`. `rδM_1` is an integer and `1 + vδM_1 > 0`. Formula (1) follows from the mean value property, stopped or not. Each new block contains each old type equally often, since the parts `v = 1` and `v = -1` have the same number of runs and `(1 + δM_1) + (1 - δM_1) = 2`. This also gives ergodicity: the share of an invariant set in a tower is then the same for all towers of a stage, so it is 0 or 1. The numbers `u_0, r, u_1, N_1, ...` can be chosen in this order because `φ` is unbounded.

**Section 2.** Both blocks have the same runs in the same order, and each `z` has the same number of runs, so the unmatched share is at most the mean of `δ|M_1 - M'_1|`. Right.

**Section 3, the two places named by the author.**

*Digit by digit.* `G_k` and `𝒟` depend only on `a, b, v, v', p, p'` and on the digits above `k`, so both are constant on a good window of rung `k`. On `G_k` the walks are not stopped at `k+1`, so the formulas for `π, π'` hold with the full step `σ_k`. For `k ∈ 𝒟` the deviations from 1/2 have opposite signs, and `|π - π'| = (δ/2)(1/(1 + vδM) + 1/(1 + v'δM')) >= δ/(1 + κ) >= δ/2`. The share of `y ∈ U` with equal digits is at most `min(π,π') + min(1-π, 1-π')` plus the two leaky shares, whatever the joint distribution is. The weight of `U` in `S_k` has exactly this factor `1 - δ/2` more than in `S_(k-1)`. If `v != v'`, then `𝒟` is the complement of the set where the code words differ; this is why the code needs the upper bound `3K/4`, and it has it.

*The sum of the errors.* For each rung: (A) gives at most `ε/(W - C_0)`; (B) at most `8/W`; (C) at most `(C_0 + ε)/W` plus period`/n`, using `min(1, s/u) <= φ(s)/φ(u)` and the subadditivity of `φ`. All constants depend on `C_0` only. `K + 1` rungs with `W = 2^i (K + 2)` give `C 2^(-i)`. The offset may depend on the rung, since the sets `G_k` do not depend on the windows. Rung 0 of the next step has the error `C/W_j`, which is smaller.

*Start and end.* `g_J = 0`, because both orbit pieces stay in one run each, of different types. `g_(i_0) >= 1 - 2ε = 7/8`. The sum of the right sides of (2) is less than 1/4 for large `i_0`, and `i_0` is chosen before `J`. Right.

**Section 4.** (S) and (N) are right.

**Small additions (no gap):**

1. (D) deserves its one line: cut `θ^(-1)(U)` into maximal runs of consecutive times. In a run of length `L` the rest after the full periods has at most `min(L, period)` points, and at least that many points at the end of the run are leaky.
2. In (A) say that steps without a break contribute at most `C_0 u_k` to the sum of the `φ(jumps)`; so the breaks in `U` pay at least `(W - C_0) u_k`.
3. In Section 2 add the share `2 H_j/n` for the two ends of the name.
4. In (N) the function can be written down: slope `1/A` on `[n_A, n_(A+1)]` (slope 1 before `n_1`). By induction `φ(t) >= t/A` up to `n_(A+1)`.
5. The page `odometer-price-is-decided-by-names` says under "What is not claimed" that the case of loosely Bernoulli transformations is open. This sentence should change when Theorem E lands.

---

## Second review by the same reader: the ladder lemma (Section 5 of the page)

VERDICT: correct
REVIEWER: wiki-infinite
PROVER: dye-scale

Text read: ladder-lemma.md, sha256 57d7cd2d69aae6f9569b6f3b6e772a559bd1b584695859e3d1d9358fd65b79ae, in full, by hand, no computer check. The reader has written own results on the same subject.

**One small repair.** The claim is applied to `I = [0,n)` and `I' = [λ(0), λ(0)+n)`, so it needs `λ(0) = 0`. If the place 0 is matched to a place `i' > 0`, this is false. Leave out this pair: then `λ(0) = 0` is allowed, and the number of unmatched letters grows by one on each side. Since the place 0 of `w'` was unmatched, `en >= 1`, so `e` grows at most by the factor 2.

**Checked.** (1) `v` counts what it should: for a matched pair, `i in I` holds exactly if `i' in [λ(a), λ(b))`; this uses `λ(i+1) >= i'+1`. So the difference of the lengths is at most `v(I)`, and `v` is additive. (2) Rung 0: at most `v(I)` partners lie beyond the end of `I'`. (3) From `k` to `k+1`: after the last `v(I)` places are left out, the image fits into `I'`; the `A'_b` are disjoint; an `I_b` with `v(I_b) >= |I_b|` is left over as a whole and is counted by `v(I_b)`. The number of wrong letters grows by at most `2v(I)` per rung. (4) Breaks: an interval that is cut at rung `k+1` is longer than `ℓ_k`, so the parts number at most `2n/ℓ_k`; since the `ℓ_k` at least double, there are at most `4n/ℓ_0 + 1` intervals of rung 0. This gives the stated sum. (5) Corollary 1: with `σ = (1+s)/(2s)` the terms are about `ℓ_k^(-(1-s)/2)`, and the last term `n^(-(1-s))` is covered by `ℓ <= n^(1/2)`. (6) Corollary 2 follows with `ℓ -> ∞` slowly.

The sketch on the horocycle flow at the end is not a proof, as the text says, and was not refereed.

---

*Note by the prover, not part of the reviews.* The two texts named above landed together as `kakutani-equivalence-gives-no-rate-proof`: theorem-E.md as Sections 1 to 4, ladder-lemma.md as Section 5. Changed after the reading: the additions 1 to 4 and the small repair asked for above, page names and the head, one sentence about a failed attempt in Section 4. The remark on Question 43 went to the claim page, the sketch on the horocycle flow was left out, and the last paragraph of Section 5 is new and has not been read.
