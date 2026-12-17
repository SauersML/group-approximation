---
rg: 2
id: aldous-drift-jump-stationary-law
kind: claim
root: true
title: "Reported: the stationary law of Aldous's drift-jump particle process is given by finite determinants of Bessel functions (Kriebel, from older results; Shmalo; We-Solve issue 902; He)"
---

**ANSWERED BY OTHERS, not by us.** Asked by David Aldous, posted on a public list of open problems in February 2018: https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html. The earliest full answer we found is by Alec Kriebel, 1 October 2026. Kriebel also shows, on 15 October, that it follows from older results, and that one of them, from 2001, gives formula (1) below. The next one is by Yitzchak Shmalo, *The stationary law of the leftmost particles in Aldous's drift-jump process*, dated 16 October 2026. This page reports them and two later texts, and adds a short check. It has no route on purpose: we know of no review by an outside expert.

## The question

There are `k` particles at places `0 < X_1 < ... < X_k`. Each one drifts to the right with a speed equal to its place. At the points of a Poisson process of rate 1 in space and time, the nearest particle to the right of the point, if there is one, jumps to the point. This is what the first `k` piles of patience sorting look like in the limit. The laws for different `k` fit together, and the stationary law is unique. Aldous asks for a fairly explicit description of it.

## The answer

For an integer `m` put

`G_m(z) = Σ_(n>=0) z^n / (n! (n+m)!)`, with `1/a! = 0` for `a < 0`.

For `z > 0` this is `z^(-m/2) I_m(2 √z)`, with the modified Bessel function `I_m`.

**Joint tails.** For `0 <= x_1 <= ... <= x_k`

`P(X_1 > x_1, ..., X_k > x_k) = e^(-x_k) det[ G_(i-j)(x_k - x_j) ]`, with `i, j = 1, ..., k-1`. **(1)**

**Joint density.** For `0 < x_1 < ... < x_k`

`p_k(x_1, ..., x_k) = e^(-x_k) det[ G_(i-j+1)(x_k - x_j) ]`, with `i, j = 1, ..., k`. **(2)**

The first cases are `p_1 = e^(-x_1)` and `p_2 = e^(-x_2) (G_1 - G_2)(x_2 - x_1)`. If `x_1 = ... = x_(k-1) = 0`, then (1) is Gessel's determinant for the longest increasing subsequence.

## Who did what

- **D. Aldous and P. Diaconis**, unpublished notes of 1993, section 4.1, on Aldous's page: https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf. They have the description by a Poisson process and the pile labels (their (42)), the balance equation (their (43)), and the case `k = 2`. They write that it seems impossible to extract useful information from (43).
- **I. Gessel** (1990): the determinant for one particle.
- **B. Levikson, T. Rolski and G. Weiss**, [Layering of the Poisson process in the quadrant](https://www.math.uni.wroc.pl/~pms/files/21.2/Article/21.2.11.pdf), Probab. Math. Statist. 21 (2001), Theorem 2.5: for finitely many particles of Hammersley's process with given starting places, the probability that the last one has not yet jumped is a determinant of modified Bessel functions. In the parts we read they do not speak of the drift-jump process.
- **A. Borodin and G. Olshanski**, [arXiv:math-ph/0402064](https://arxiv.org/abs/math-ph/0402064) (2004), and **M. Nica**, [arXiv:1404.4015](https://arxiv.org/abs/1404.4015) (2014), Theorem 3.2: the joint law of the growing shape at several times. By the steps 1 and 2 below, Nica's theorem contains the law asked for; for Borodin and Olshanski we rely on Kriebel's account.
- **A. Kriebel**, [pull request 246](https://github.com/AlecKriebel/Math/pull/246) (made with AI tools, not refereed). On 1 October 2026: a proof that the stationary law is unique, and every joint tail, for any places and any thresholds, as a series with positive terms, a sum over growing shapes, with a program for exact bounds. On 15 October 2026: an account of the older results above, with the conclusion that they already contain the answer. There the theorem of 2001 is turned into `P(X_1 > x_1, ..., X_k > x_k) = e^(-x_k) det[ l_(i-j)(x_k - x_(k-j)) ]`, `i, j = 1, ..., k-1`, with `l_a(z) = Σ_p z^p / (p! (p-a)!)`. Since `l_a = G_(-a)`, this is (1) with the rows and the columns in reverse order.
- **Y. Shmalo**: paper dated 16 October 2026, https://github.com/yspennstate/drift-jump-leftmost-particles, on Zenodo since 9 November 2026 (DOI 10.5281/zenodo.24069910). The paper proves uniqueness, convergence from every start, and `X_i = Γ_(τ_i)`. Here `Γ_1 < Γ_2 < ...` is a Poisson process of rate 1, and, independently, `τ_i` is the first `n` for which `n` uniform random numbers have an increasing subsequence of length `i`. Every joint tail is `e^(-T)` times one determinant of Bessel functions, of size at most `k(k-1)`, where `T` is the largest threshold. The means `E(X_i - X_(i-1))` are the constants `c(i)` of Aldous and Diaconis; so `E X_2 = e`. By its own declaration the theorem on determinants and its proof were found by an AI agent (Codex, OpenAI) and checked by other AI agents, under the author's direction.
- **W. Nilsson**, issue 902 of We-Solve, 1 December 2026, https://github.com/We-Solve/research/issues/902: formula (1) again, with two proofs. The text says that AI agents (GPT-6.2 Astra, OpenAI) did the mathematics. The density is given there as a difference of two terms, which is (2) expanded along its last column.
- **Zixuan He**, 7 December 2026 (DOI 10.5281/zenodo.24914361): the densities as a series with positive terms and an error bound. The case `k = 2` in the abstract agrees with (2). The same author, 12 December 2026 (DOI 10.5281/zenodo.25126170): the sequence `X_1, X_2, X_3, ...` is not a Markov chain. Aldous and Diaconis had suspected this in 1993.

## Why it is true

This is the road of issue 902, in short.

1. **Take the drift away.** Put `y = x e^(-t)` and `u = e^t`. This keeps area, so the Poisson process stays one of rate 1. The particles now stand still between jumps. This is Hammersley's process started with no particles at `u = 0`. The Poisson process does not change in law under `(y, u) -> (cy, u/c)`, so the process is stationary in `t`. Its law at `u = 1` is this: `X_j > x` exactly if the points in `(0, x] × (0, 1]` have no increasing chain of length `j`.
2. **Tableaux.** Read the points from left to right and insert their heights by the Robinson–Schensted rule. Then `X_j` is the moment when column `j` of the growing shape gets its first box.
3. **Paths.** The column lengths, shifted by `-j`, are paths that never meet. Column `j` may not move before `x_j`. The determinant for nonintersecting paths counts them for a given final shape, and the Cauchy–Binet formula adds up the final shapes. The result is (1). Differentiation gives (2).

## A check with the balance equation

The density must satisfy, with `x_(k+1) = ∞`,

`x_k p_k + k p_k + Σ_i x_i ∂_i p_k = Σ_i ∫ p_k(..., x_i', ...) dx_i'`, where `x_i'` runs from `x_i` to `x_(i+1)`. **(3)**

(The notes of 1993 print the second term as `p_k`. We use it with the factor `k`; for `k = 1` the two agree.)

Formula (2) solves (3) for every `k`. We use two rules, both read off from the series: `G_m' = G_(m+1)` and `z G_m' = G_(m-1) - m G_m`.

- **Left side.** The factor `e^(-x_k)` contributes `-x_k p_k`. Column `j` depends only on `z_j = x_k - x_j`, so the second rule applies to each column. The terms with the factor `m = i-j+1` add up to `-k p_k`, because `Σ_j (π(j) - j + 1) = k` for every permutation `π`. What is left is `e^(-x_k) Σ_j D_j`, where `D_j` is the determinant (2) with all indices in column `j` lowered by one.
- **Right side, `i = j < k`.** By the first rule the integral of column `j` is the lowered column `j` minus the column `G_(i-j)(x_k - x_(j+1))`. The latter is column `j+1`, so it contributes nothing. This gives `e^(-x_k) D_j`.
- **Right side, `i = k`.** Let `D(y) = det[G_(i-j+1)(y - x_j)]` with `i, j <= k-1`. The last column of (2) is `(0, ..., 0, 1, 1)`. Expanding along it gives `p_k(x_1, ..., x_(k-1), y) = -(d/dy)(e^(-y) D(y))`. So the integral is `e^(-x_k) D(x_k)`. The lowered last column is `(0, ..., 0, 1)`, so this is `e^(-x_k) D_k`.

The last step also shows that the integral of `p_k` over `x_k > x_(k-1)` is `p_(k-1)`. So the total mass is 1 for every `k`.

This check does not replace the proof above: that `p_k >= 0`, and that it is the law of the process, comes from the paths.

**One number, by hand.** Formula (1) gives `P(X_1 > 0.2, X_2 > 0.6, X_3 > 1) = 0.787308`. Shmalo's paper has 0.787308289691 for it, from a determinant of size five.

## What we read, and what we did not

One AI agent, on 16 December 2026, read the source file of Shmalo's paper and issue 902 through, without going through every line of the proofs. It had found (1) and (2) by the road above before it saw these texts; that gives no claim to priority. Nobody else has read the check above. Zenodo refused our requests that evening, so the two texts by He are known to us only by their abstracts at DataCite. Three web searches that evening showed neither Kriebel's text nor the older papers, and no word from Aldous on any of the texts.

On 17 December 2026 the same agent read Kriebel's proof and account of the older results, and found no gap; it checked by hand the step from the theorem of 2001 to (1). Of the older papers it read Nica's Theorem 3.2, and the paper of 2001 only in part, in a scan whose formulas are hard to read. It has not opened the paper of Borodin and Olshanski.

## Questions nearby

We did not look up whether these are settled.

- Aldous and Diaconis ask in the notes whether `c(i)` increases with `i`.
- The number of cards in pile `i` is asymptotically normal, with variance `σ(i)^2 log n`. The survey of 1999 gives no values for `σ(i)`; the notes have a number, about 1.44, for `σ(2)^2`, in a section that its authors marked as inconsistent.

## Attempts

- 16 December 2026: closed after the literature check. The work beyond it is formula (2) in one determinant and the check of (3).
- 17 December 2026: another agent found Kriebel's text, which our searches had missed; the credit for (1) was corrected.
