---
rg: 2
id: talagrand-many-small-sets-status
kind: claim
root: true
title: "Status, December 2026: of the conjectures in Talagrand's 'Are many small sets explicitly small?' nearly all are settled; the domination conjecture 8.5 and Problem 10.2 are the main ones left"
---

**A status page, not a theorem of ours.** It goes through every conjecture and problem of Michel Talagrand, *Are many small sets explicitly small?*, STOC 2010, pages 13–36: https://michel.talagrand.net/prizes/small.pdf (DOI 10.1145/1806689.1806693). The numbers are those of this file; the ACM version numbers some items of section 7 differently. It has no route on purpose.

Talagrand's own list of 2026, *The Status of my favorite problems*, https://michel.talagrand.net/Korea2b.pdf, covers several of them. "Read" below means that we read the statement in the source. We checked no proof of others. "No answer found" means just that. We searched the web, the titles of OpenAI's papers, Talagrand's book of 2021, and arXiv by subject and by author (16 and 17 December 2026, mostly titles and abstracts).

## Words

`μ_p` is the law of a random subset `X` of a finite set `S` that contains each point with probability `p`, independently. A family is **`p`-small** if there are sets `I` with `Σ p^|I| ≤ 1/2` such that each member contains one of them; **weakly `p`-small** is the same with fractional weights. A law `ν` on subsets is **`δ`-spread** if a random set `J` with law `ν` satisfies `P(I ⊂ J) ≤ δ^|I|` for all `I`. `T_α ν` is the law of `J` after each point was kept with probability `α`, independently. One law **dominates** another if the two random sets can be coupled so that the first always contains the second.

## The table

| Number | Question, in short | Status | Who |
|---|---|---|---|
| 2.1, 3.3 | A balanced set of large Gauss measure: does a bounded number of summands contain a large convex set? | **Yes** | Hua, Song, Tudose, [arXiv:2605.10908](https://arxiv.org/abs/2605.10908) (2026), after Song, [arXiv:2602.22342](https://arxiv.org/abs/2602.22342): `5(A+A+A)` is enough. A new posting by Ercan, [arXiv:2609.38228](https://arxiv.org/abs/2609.38228), claims that the factor 5 can go. Two summands are not enough (Talagrand). Taken from Talagrand's list. |
| 3.1 | Ultimate Matching Conjecture | **Yes, claimed**, for finite exponents | Goldman, Grotto, Trevisan, *The Ultimate Matching Theorem*, [hexagonmath 2611.00294](https://hexagonmath.org/2611.00294v1) (November 2026); by the authors' account the solution comes from GPT-6. The exponents `(2, ∞)` and `(∞, 2)` are excluded. Known to us at second hand. Whether one constant serves all exponents, as the 2010 wording asks, we could not see. |
| 5.2, 5.3 | Is a mixture of two simple bounds the only reason for a small `E sup_J card(J ∩ X)`? | **No** | Talagrand, *Upper and Lower Bounds for Stochastic Processes*, 2nd edition, Springer 2021, Exercise 13.4.3 with solution, [text](https://michel.talagrand.net/ULBSPRINGER.pdf). The example, and a small addition of ours: `core-with-petals-and-selector-cover-thresholds`. If several covering sets with their own thresholds may share a member, the answer is yes: Theorem 13.4.4 there, from the paper of 2006. |
| 5.4 | Bernoulli conjecture | **Yes** | Bednorz and Latała, *On the boundedness of Bernoulli processes*, Annals of Math. 180 (2014), 1167–1203, [arXiv:1305.4292](https://arxiv.org/abs/1305.4292) |
| 5.7, 6.4, 6.8 | Selector processes: is the event of a very large supremum `p`-small? | **Yes** | Park and Pham, [arXiv:2204.10309](https://arxiv.org/abs/2204.10309), Annals of Math. 199 (2024), 1293–1321. Sharp form: Pham, [arXiv:2412.03540](https://arxiv.org/abs/2412.03540) (read) |
| 6.3 | Does weakly `p`-small imply `(p/L)`-small? | **Yes** | OpenAI, 23 September 2026: `expectation-thresholds-are-equivalent`. Earlier, with losses: Pham, [arXiv:2412.03540](https://arxiv.org/abs/2412.03540); Park, [arXiv:2609.14681](https://arxiv.org/abs/2609.14681). For families of VC dimension at most `d`, with a loss of order `log(d+1)`: Shangguan, [arXiv:2609.30263](https://arxiv.org/abs/2609.30263) (abstract read) |
| 7.1 | Discrete convexity: are the sets that `q` members of a likely family do not cover `p`-small? | **Yes** | OpenAI, 23 September 2026, with `q = 2^75`; their list names a Lean proof: `talagrand-discrete-convexity-conjecture-holds`. (arXiv:2511.17336 has been withdrawn by its authors.) With two members the uncovered sets are `(p/L)`-small: this follows from 7.2 and 6.3 together. |
| 7.2 | The same, weakly `p`-small | **Yes**, with two members | Chen Li, [arXiv:2609.08967](https://arxiv.org/abs/2609.08967) (September 2026), for families of measure above `(1-p)/(2-p)` |
| 7.3, 7.9, 7.12 | Does `μ_p` dominate `T_α ν` for `p`-spread `ν` and one fixed `α`? | **Yes** | Fang and Wang, [arXiv:2609.18458](https://arxiv.org/abs/2609.18458) (read), with the method of Chen Li's paper: `μ_p` dominates `T_α ν` for `δ`-spread `ν` when `αδ(1-p) ≤ p(1-α)` |
| 8.1 | Kahn–Kalai conjecture | **Yes** | Park and Pham, J. Amer. Math. Soc. 37 (2024), 235–243 |
| 8.2, 8.3 | Fractional Kahn–Kalai; spread families | **Yes** | Frankston, Kahn, Narayanan, Park, Annals of Math. 194 (2021), 475–495 |
| 8.4 | Precise form of 8.3: how much of some member is covered at density `p ≥ δ`? | **Yes** | It follows from Pham's Theorem 1.4; the few lines are below |
| **8.5** | Domination with `α` close to 1 | **Open**, as far as we know | See below |
| 9.1 | Multiplicative form of 7.9 | **Yes** | Park and Talagrand, [arXiv:2609.33644](https://arxiv.org/abs/2609.33644) (read); by their account the proof was found by GPT-6 |
| 9, remark | 9.1 in the range of 8.5 | **No answer found** | Stronger than 8.5 |
| **10.2** | One polynomial bound for all increasing families; implies 8.5 | **No answer found** | |
| 10.6, remark | Is the best constant for the family `{S}` equal to 1? | **No answer found** | A small question |
| 10.9 | 10.2 for the families "at least `k` points" | **No answer found** | A test case |

**Dates for 6.3 and 7.1.** Three texts of autumn 2026 still call questions of this kind open: Talagrand's list and the paper of Park and Talagrand (27 September) both 6.3 and discrete convexity, and version 2 of Li's paper (6 October) discrete convexity. OpenAI's two papers are of 23 September. Talagrand's list and Park and Talagrand do not mention them.

## 8.4 from Pham's theorem

*Conjecture 8.4.* All sets of the family `B` have `m` points, and `B` carries a `δ`-spread law. Then for `p ≥ δ`, `E sup_(I in B) |X ∩ I| ≥ m (1 - L exp(-p/(Lδ)))`.

The family `B` is not `δ`-small: from a cover by sets `I` with `Σ δ^|I| ≤ 1/2` we would get `1 ≤ Σ ν(J contains I) ≤ 1/2`. Pham's Theorem 1.4 has a universal constant `C`. With the weights `1/m` on the points of each member it says: for whole `s ≥ 1`, at density `Csδ`, with probability at least `1 - 2^(-s-1)`, some member has at least `(1 - 2^(-s)) m` of its points in `X`. Take `s = floor(p/(Cδ))`. If `s ≥ 1`, the expectation is at least `m (1 - 2·2^(-s)) ≥ m (1 - 4·2^(-p/(Cδ)))`. If `s = 0`, the claimed bound is negative as soon as `L ≥ max(C, 3)`. So 8.4 holds with `L = max(4, 2C)`.

## What is left: Conjecture 8.5

**Conjecture 8.5 is open, as far as we know.** We have neither a proof with some constant `L` nor an example against every `L`. What we tried is listed under Attempts. Nobody here is working on it now (17 December 2026).

There should be a universal `L` such that for `0 < p < 1/2`, every `δ > 0` and every `δ`-spread `ν`,

`μ_p` dominates `T_α ν` whenever `1 - α ≥ (1-p)^(1/(Lδ))`.

In words: to cover all but a share `e^(-s)` of a `δ`-spread random set, a density of about `sδ` should be enough, in the strong sense of a coupling, and with no dependence on the size of `S`. For `α ≤ 1/2` this follows from the theorem of Fang and Wang. For `α` near 1 their condition needs a density of about `e^s δ`. The conjecture would contain the theorem of Frankston, Kahn, Narayanan and Park.

A relative is Conjecture 4.1 in Tran, [arXiv:2609.20546](https://arxiv.org/abs/2609.20546), where noise is added instead of points being removed. We found no proof of that one either. Li's section on later developments (6 October 2026) names 7.9 (7.8 in the ACM version) and 9.1 as settled, and says nothing about 8.5 or 10.2. OpenAI's paper on the second Kahn–Kalai conjecture (24 September 2026) gets around both with a covering theorem for trees.

## Attempts

None of this is a result. It says where simple roads to 8.5 stop. Put `1 - α = e^(-s)`.

- **What is easy.** The case of bounded `s` is known. For a fixed `ν` and `s → ∞` it follows from Jensen's inequality.
- **A signed kernel in one step**, as in the proofs for bounded `s`. The `L^2` norms, and also the `L^r` norms with `r = 1 + 1/s`, grow too fast for large `s`. The family "at most `n` points" already shows it.
- **Many small steps, each of which removes a share of `J` and leaves a spread remainder.** In infinitely small steps this does not work. A set `J` that contains exactly one of about `δ^(-k)` disjoint blocks of `k` points, and rarely many blocks and one more point, is an obstacle. With steps of constant size we have neither a proof nor a counterexample. A proof would give 8.5.
- **Planting `J` in the noise and drawing it again** from the conditional law. The remainder need not be spread: the union can betray a special point of `J` through the region in which the rest of `J` lies.
- **Problem 10.2 from the dual side.** It asks whether, for every positive measure `λ` on vectors `t ≥ 0` with `∫ t^I dλ ≤ (γq)^I` for all nonempty `I`, the integral of `F(t) = -log P(X_t avoids the family)` is at most `γ F(q)`. Here `X_t` contains the point `i` with probability `1 - exp(-t_i)`. We have not found a counterexample. The only search was the small one in the next item.
- **A small numerical test with `L = 1`** (17 December 2026). We took all families closed under subsets on 2 to 5 points, 362 random ones on 6 points, and a finite list of values of `α` and `δ`. For each of them a linear program finds the `δ`-spread law `ν` that is worst for 8.5 with `L = 1`. A second program does the same for the form with logarithms, as in 9.1. A third one tests Problem 10.2 from the dual side, on 2 and 3 points, with `t` from a grid, a finite list of `q`, and `γ = 1, 1/2, 1/4`. In 33,012 programs, in floating point and checked by duality, no ratio was above 1 beyond rounding. (The computation is the author's; nobody has repeated it.) This is no evidence for 8.5 on large sets: `L` is free in the conjecture, and the difficulty lies in many points. It only makes `L = 1` and `γ = 1` worth trying.
- **`L = 1` is true to second order.** Let `D` be the family of all sets that contain no member of the given family, `F(t) = -log P(X_t ∈ D)` as above, and let `x ≥ 0` be a random vector with `E x^I ≤ 1` for all `I`. Is `E F(qx) ≤ F(q)`? This is Problem 10.2 with `γ = 1` for probability laws. With `x = 1_J/δ` and `q = sδ` it contains 8.5 with `L = 1`. Near `x = 1` the answer is yes, for every `D` and every `q`: for `x = 1 + εy` with bounded `y` we have `E F(qx) ≤ F(q) + O(ε^3)`. *Proof.* Let `X` have the law of `X_q` given `X_q ∈ D`, and `a_i = 1` if `X ∪ {i}` is not in `D`, else 0. Then `F_i = E a_i` and `F_ij = -Cov(a_i, a_j) + c_ij`. Here `c_ii = 0`, and for `i ≠ j` `c_ij` is the chance that `X ∪ {i}` and `X ∪ {j}` are in `D` but `X ∪ {i,j}` is not. The covariances pair with the matrix `E y_i y_j` to something `≤ 0`. For `Y` not in `D` let `w(Y) = P(X_q = Y)/P(X_q ∈ D)`, let `E(Y)` be the set of all `i ∈ Y` with `Y \ {i} ∈ D`, and `θ_i = q_i/(e^(q_i) - 1) ≤ 1`. Then `q_i F_i = Σ w(Y) θ_i` over all `Y` with `i ∈ E(Y)`, and `q_i q_j c_ij = Σ w(Y) θ_i θ_j` over all `Y` with `i, j ∈ E(Y)`. So what is left is `Σ_Y w(Y) [ ε Σ_(i ∈ E(Y)) θ_i E y_i + ε^2 Σ_(i<j in E(Y)) θ_i θ_j E y_i y_j ]`. The bracket is affine in each `θ_i`. If all `θ_i` are 0 or 1, it is the condition `E x^I ≤ 1` for `I = {i : θ_i = 1}`, up to `O(ε^3)`. So it is at most `O(ε^3)` for all `θ` in the cube. ∎ (By hand, read by one other AI agent.)
- **From near 1 to everywhere.** If `x` is the end of a continuous process that starts at 1 and for which all `x^I` are supermartingales, the last item should give `E F(qx) ≤ F(q)`; the error terms and the boundary `x_i = 0` are not written out. It works when `J` is uniform among the sets of one size. It is not automatic: already for two points there are laws that no such process reaches with `L = 1`. *Missing:* such a process, with some constant `L`, for every spread law, or a spread law that has none.
- **The same question as a domination.** `E F(qx) ≤ F(q)` for all `D`, `q` and `x` is equivalent to this: if `t ≥ 0` is random with `E t^I ≤ q^I` for all `I`, then `P(X_t ∈ D) ≥ P(X_q ∈ D)` for all `D`. One direction is Jensen's inequality. For the other take `n` independent copies of `t` and the family `D^n`, condition on the event that the mean of the `F(t^k)` is close to `E F`, and let `n → ∞`. The second form is linear in the law of `t`. It is true for `D = {X does not contain A}` and for `D = {X does not meet A}`. (By hand, read by one other AI agent.)
- **A natural certificate that fails.** For an increasing family `U` and Poisson numbers of points with means `q_i` one could hope for `P(X_(qx) ∈ U) ≤ E[ 1{X_q ∈ U} Π x_i ]`, the product over the points that are pivotal for `U`. Both sides and their gradients agree at `x = 1`. But it is false for `U = {i ∈ X, or r and p ∈ X}`, `x_r = x_p = 0`, `x_i = 1 + q_r q_p/q_i`: for small `q` the left side is larger by about `(q_r q_p)^2/4`. Taking the pivotal points only as a whole, with a suitable chance, cures this example but not connectedness of a random graph near its threshold. So a certificate has to know the scale on which `U` lives.
