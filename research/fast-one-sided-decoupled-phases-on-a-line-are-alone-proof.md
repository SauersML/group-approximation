---
rg: 2
id: fast-one-sided-decoupled-phases-on-a-line-are-alone-proof
kind: route
title: Relative entropy used twice, once from each of two neighbouring phases
target: fast-one-sided-decoupled-phases-on-a-line-are-alone
requires:
  - fast-phases-on-a-line-are-far-apart-in-entropy
---

Notation as in the claim; `q = log(1/p)`. `D_n(nu | mu)` is the relative entropy of the marginals on an interval of length `n`. A translation invariant stationary measure has a unique decomposition into phases: it gives a space-time measure invariant under both shifts, and the ergodic parts of that measure have the same transition probabilities.

We write the tools for surroundings on the left, with the chain rule from left to right. T1 and T3 use only (S+), T4 and T5 only (S-). For the other side run the chain rule from right to left; the starts below do not depend on this choice.

## Tools
**T1. Densities.** Let `mu` satisfy (S+). For translation invariant `nu` the limit `h(nu | mu) = lim D_n(nu | mu)/n` exists, and `0 <= h <= q`.
*Proof.* Take blocks of length `l` with gaps `w(l)`. By (S+) the mean of `log nu(X_block | left)/mu(X_block | left)` is at least the mean of `log nu(X_block | left)/mu(X_block)` minus `c(l)`. The latter is `D_l(nu | mu)` plus a mutual information. So `D` on the union of `m` blocks is at least `m (D_l - c(l))`, and `liminf D_N/N >= (D_l - c(l))/(l + w(l))` for every `l`. []
- *Two parts.* `h(a nu_1 + (1-a) nu_2 | mu) = a h(nu_1 | mu) + (1-a) h(nu_2 | mu)`, since mixing two laws changes `D` by at most `log 2`.
- *Many parts.* If `nu` is a mixture of phases `mu_k`, `k ≠ i`, then `h(nu | mu_i) >= inf_k h(mu_k | mu_i)`. Indeed `D_n(nu | mu_i)` is the mean of `D_n(mu_k | mu_i)` minus (`H_n(nu)` minus the mean of `H_n(mu_k)`). The bracket is `o(n)`, because the entropy density of a mixture of translation invariant laws is the mean of the densities (K. Jacobs). Then use Fatou's lemma.
- *Distance.* `h(mu_k | mu_i) >= g/(2r)` for `k ≠ i`, by the required claim, as the constants are common.

**T2. Monotone.** Let `nu_s` be the law of a run at time `s` and `mu` stationary. On intervals that shrink by `r` at both ends in each step, `D(nu_s | mu)` does not increase.

**T3. Lower bound.** Let `L -> infinity`. Cut a window whose length is a fixed multiple of `L` into cells of length `eL`, with `e > 0` fixed. Let `nu*` be the mean of `nu_s` over `s` in `[KL, (K+d)L]`, seen on the window. In each cell take the mean of the local laws of `nu*` over all places. Along a subsequence these means converge in every cell `z` to a law `rho_z`. One step in time or place changes them by `O(1/L)`, so `rho_z` is stationary and translation invariant. If `mu` satisfies (S+),
`liminf D(nu* | mu)/L >= e sum_z h(rho_z | mu)`.
*Proof.* As in T1 with blocks of a fixed length `l`, averaged over the `l + w(l)` positions of the blocks, with convexity of `D` inside each cell. Let first `L`, then `l` go to infinity. The number of cells is fixed. []

**T4. Price of a start.** On a window let a start consist of independent pieces, each of a length of order `L` with the marginal law of some phase, and between neighbours gaps of length `w* = o(L)` with one fixed pattern, `w* >= w` at the lengths of all pieces. If `mu` satisfies (S-), then `D(start | mu)` is at most the sum of `|P| h(mu_P | mu)` over the pieces `P` with laws `mu_P`, plus `o(L)`.
*Proof.* Chain rule from left to right. A gap costs at most `w* q`. For a piece let `B` be everything left of the gap before it. Given `A` and `B`, the gap letters take any values with probability at least `p^(w*)` (fix the time before). So `mu(A, gap, B) >= p^(w*) exp(-c) mu(A) mu(B) >= p^(w*) exp(-c) mu(A) mu(gap, B)`, and the piece costs at most `D(piece | mu) + c + w* q`. All lengths are of order `L`, so the errors are `o(L)`. []

**T5. Holes close.** Let `mu_i` be fast with rate `g` and satisfy (S-), and let `K > q/g`. Let a start have independent pieces with the law `mu_i` on `[-M,0]` and `[L,L+M]`, `M` of order `L`, any law on the hole between them, and gaps as in T4. Then for `s` in `[KL,(K+d)L]` all local laws at distance `> rs` from `-M` and `L+M` are those of `mu_i` up to `o(1)`.
*Proof.* As in T4 the density of the start with respect to `mu_i` on `[-M,L+M]` is at most `p^(-L) exp(o(L))`. For a local event `A` on `J` let `f` be the probability of `A` at time `s` given the start. The mean of `|f - mu_i(A)|` under the start is at most `p^(-L) exp(o(L)) 2C (|J| + 2rs)^C exp(-gs)`, which tends to 0. []

## Proof of the theorem
Suppose there are at least two phases. Fix rational numbers `K > q/g` and `d > 0`, put `M = 4r(K+d)L`, and fix `eps < 1/(4r(K+d))`. Fix a phase `mu_i` and let `I >= g/(2r)` be the infimum of `h(mu_k | mu_i)` over `k ≠ i`. Choose `j ≠ i` with `h(mu_j | mu_i) <= (1 + eps) I`. Choose the cells such that `eL` is an integer and all points named below, also `M/4` and `M/2` from them, are ends of cells. Use the same `w*` in both steps. All windows have a length of order `L` and reach more than `2r(K+d)L` beyond the pieces named; outside pieces are intervals. In T3 the relative entropy is taken on the last and smallest window.

Let `a_i(rho)` be the weight of `mu_i` in the decomposition of `rho` into phases. It is affine in `rho`.

**Wedges.** `W_ij` is the start "law of `mu_i` on the left, gap, law of `mu_j` on the right". At times `s <= (K+d)L` we have `rs <= M/4`, so within `M/2` of a boundary of one of the starts below the law is exactly that of the wedge there. Take one subsequence for both wedges. Let `G` be the gain of `mu_i` in `W_ij` and `W_ji` together: `e` times the sum over the cells of `a_i(rho_z)` minus its value at the start (1 or 0).

**Step 1: `G >= -eps M/L`.** Start with `mu_j` on `[0,M]` and `mu_i` outside. By T4 it costs `M h(mu_j | mu_i) + o(L)` relative to `mu_i`. By T1, `h(rho_z | mu_i) >= (1 - a_i(rho_z)) I`. By T2, convexity in time, and T3,
`e sum_z (1 - a_i(rho_z)) I <= (M/L) (1 + eps) I`.
At the start `e sum (1 - a_i)` was `M/L`.

**Step 2: `G <= -1`.** Start with `mu_i` on `[-M,0]` and `[L,L+M]`, and `mu_j` on `[0,L]` and outside. By T4 it costs `2M h(mu_i | mu_j) + o(L)` relative to `mu_j`. By T5 all cells between `-3M/4` and `L + 3M/4` have `rho_z = mu_i`. At `-M` stands the wedge `W_ji`, at `L+M` the wedge `W_ij`. So `e sum_z a_i(rho_z) = (2M + L)/L + G`. By T1, `h(rho_z | mu_j) >= a_i(rho_z) h(mu_i | mu_j)`. So
`h(mu_i | mu_j) ((2M + L)/L + G) <= h(mu_i | mu_j) 2M/L`, and `h(mu_i | mu_j) > 0`.

Together `4r(K+d) eps = eps M/L >= 1`, against the choice of `eps`. []

## The consequence for a memory
Let there be more than one phase. By the theorem one of `mu_i`, `mu_j` fails (S+) on both sides, or fails (S-) on both sides. If on one side the inequality held for every `s > 0` with `c(n) = w(n) = sn` and all large `n`, then letting `s` tend to 0 slowly with `n` would give `c, w = o(n)`. So it fails for some `s > 0` and infinitely many `n`. []
