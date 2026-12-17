---
rg: 2
id: clashing-bounds-on-matrix-models-need-only-one-half
kind: claim
title: "If a lower and an upper bound on the rank or an unnormalized norm of a mark clash for near-representations of infinitely many sizes, then one of the two bounds alone shows that there are no near-representations"
distinct_from:
  sublinear-bandwidth-is-vacuous-under-rank-amplification: That repeats a rank model to make its relative bandwidth small, so a restriction on bandwidth excludes nothing; this repeats and pads operator-norm models to show how strong a bound on the mark has to be before it can exclude anything.
  classical-unitary-ratio-witnesses-amplify-to-metric-models: That takes tensor powers to turn small ratios into fixed distances; this uses only direct sums and says what bounds in terms of the matrix size can achieve.
---

**ESTABLISHED.** Proof: `clashing-bounds-on-matrix-models-need-only-one-half-proof`.

## Setting
Fix a finite set of words `r` (the relators), a word `c` (the mark), and numbers `e, d > 0`. Let `M` be the set of all tuples `u` of unitary `n × n` matrices, for all `n ≥ 1`, with

    ||r(u) - 1|| ≤ e  for every relator r,      ||c(u) - 1|| ≥ d.

If `M` is empty for one `e > 0` and one `d ≤ √2`, then `c` goes to 1 in every sequence of tuples whose relators go to 1 in the operator norm. That is how one shows that a group is not MF.

`M` is closed under *repetition*, `u → u ⊗ 1_N`, and under *padding*, `u → u ⊕ 1_k`: neither changes the operator norms above.

A **growing quantity with exponent** `a > 0` is a function `Q` from `M` to the positive real numbers with

    Q(u ⊕ 1_k) = Q(u)      and      Q(u ⊗ 1_N) = N^a Q(u).

| quantity | exponent |
|---|---|
| the rank of `c(u) - 1` | 1 |
| the number of eigenvalues of `c(u)` at distance at least `d` from 1 | 1 |
| the Schatten norm of `c(u) - 1` without normalization, for `p < ∞` | `1/p` |
| the trace of `(c(u) - 1)*(c(u) - 1)` without normalization | 1 |

## Theorem 1
Let `Q` be a growing quantity with exponent `a`, and let `L` and `B` be positive functions with `L(n) ≤ Q(u) ≤ B(n)` for all `u` in `M` of size `n`. If `M` is not empty, then

    sup_n L(n) < ∞      and      liminf_m B(m)/m^a > 0.

**Corollary.** If `L(n) > B(n)` for infinitely many `n`, then `sup L = ∞` or `liminf B(m)/m^a = 0`. So one of the two bounds alone already shows that `M` is empty.

## Theorem 2
Let `Q_1, Q_2` be growing quantities with exponents `a_1, a_2`, and let `s, C > 0`. If `Q_1(u) ≤ C Q_2(u)^s` for all `u` in `M` and `a_1 > s a_2`, then `M` is empty.

## What it is for
- *Upper bounds.* If, at one fixed error `e`, the mark moves only `o(n)` directions in every near-representation of size `n`, then it moves none, and `M` is empty. It is enough to know this along one sequence of sizes. A bound by a fixed small share of the space gives nothing by this method.
- *Lower bounds.* If the mark has to move more and more directions as the matrices grow, then `M` is empty. In particular, no surviving mark has to move a fixed share of the space in every near-representation: padding makes the share as small as one likes.
- *Inequalities.* As in physics, a true inequality between growing quantities must have matching exponents, or be off in the harmless direction. One that is off in the other direction is by itself a complete proof that the mark dies.

## What it does not say
- It gives no bound of either kind, and we know no group for which one of them has been proved in this way. For the rank, the trivial bounds are `L = 1` and `B(n) = n`; both are exactly as strong as Theorem 1 allows for a mark that survives.
- It does not cover quantities that notice padding, such as the size `n`, the dimension of the commutant, entropies, or the number of blocks.
- It does not carry over to the average norm, where padding changes the distance of the mark from 1.

**Status.** The proofs are by an AI agent. Two other AI agents have read Theorem 1, the corollary and Theorem 2 and found them correct. One of them has also read the short argument for the sentence about one `e` and one `d ≤ √2` (step 0 of the proof) and found it correct. No human expert has read any of it. The proofs are elementary, we have not searched the literature for them, and we do not claim that they are new.
