---
rg: 2
id: exact-rates-for-dependent-random-elements
kind: claim
title: "For independent simple random walks on a free group with a free basis, the exact exponential rate of the event that j walkers lie in a common subgroup of rank k; in continuous time at most R walkers are dependent essentially only when one of them is back at 1; in steps, R walkers have the same cause for R ≤ 14 and an even number of steps, but from R = 15 on the cause is a common subgroup of rank R-1"
distinct_from:
  random-elements-are-independent-like-vectors: that page has an upper bound for all torsion-free groups with the Atiyah property and all generating sets; this page has the exact rate, only for free groups with a free basis.
---

Random elements of a free group are usually free generators of a subgroup. Sometimes they are not. What has happened then? This page gives the exact rate, and with it the answer for `R` walkers. In continuous time there is only one cause. After an even number of steps there are two possible causes, and which one it is depends on the rank.

**Setting.** Let `F` be the free group of rank `R ≥ 2`, and let `q = 2R - 1`. A walker starts at 1 and multiplies again and again by one of the `2R` letters (a free basis and its inverses), chosen with equal chance. *In time* each letter comes at rate 1; *in steps* the walker makes exactly `n` steps. Different walkers are independent. For elements `g_1, ..., g_j` let the *rank* `r(g_1, ..., g_j)` be the smallest rank of a subgroup of `F` that contains them all. We call them *independent* if `r = j`. Then they are a free basis of the subgroup that they generate. (By a theorem of Jaikin-Zapirain this is the rank of the matroid on the page `random-elements-are-independent-like-vectors`. We do not need this here.) For `0 ≤ i ≤ R` put

`w_i = max(2i - 1, √q)` and `μ_i = w_i + q/w_i`.

So `μ_0 = 2√q` and `μ_R = 2R`.

**Theorem 1 (exact rate).** Let `0 ≤ k < R` and `k < j`. The places of `j` walkers have rank at most `k`

- at time `t` with probability `e^{-(E+o(1))t}`, where `E` is the smallest of the numbers `(j - k + i)(2R - μ_i)`, `0 ≤ i ≤ k`;
- after `n` steps with probability `(M+o(1))^n`, where `M` is the largest of the numbers `(μ_i/2R)^{j-k+i}`, `0 ≤ i ≤ k`. (This is for even `n`. For odd `n` leave out `i = 0`; if `k = 0`, the probability is 0.)

The number with index `i` belongs to the following event: `j - k + i` of the walkers are in a common subgroup of rank `i`, and the other `k - i` walkers may be anywhere. For `i = 0` this means that `j - k` walkers are back at 1.

**Theorem 2 (in time there is one cause).** Let `2 ≤ j ≤ R`. There is an `ε > 0` such that at time `t`

`P(the places are not a free basis of a subgroup) = j·P(one given walker is at 1)·(1 + O(e^{-εt}))`,

and the same holds with "are dependent" on the left. So if the places are dependent, then, with probability tending to 1, exactly one walker is at 1. The rate is `(√q - 1)²`.

**Theorem 3 (in steps the cause changes at rank 15).** Let `R` walkers make `n` steps each.

- *If `R ≤ 14`* and `n` is even, then the places are dependent with probability `(√(2R-1)/R + o(1))^n`, and if they are dependent, then, with probability tending to 1, exactly one walker is at 1.
- *If `R ≥ 15`*, then the places are dependent with probability `(M_R + o(1))^n`, where `M_R = (1 - (1/R)(1 - 1/(2R-3)))^R`. If they are dependent, then, with probability tending to 1, all `R` walkers are in a common subgroup of rank `R - 1`, and any `R - 1` of them are independent. In particular none is at 1.

The number `M_R` is larger than `1/e` and tends to `1/e`. The change comes where `√(2R-1)/R` falls below `M_R`, that is, near `R = 14.1`. (It falls below `1/e` near `R = 14.26`.)

*Fewer walkers.* For `R - 1` or `R - 2` walkers the cause changes, too, but much later. Let the number of steps be even. By a calculation with Theorem 1 the first ranks with the second cause are `R = 15` for `R` walkers, `R = 107` for `R - 1` walkers and `R = 801` for `R - 2` walkers. The reason: for fixed `d` the rate of `R - d` walkers in a common subgroup of rank `R - d - 1` tends to `e^{-(d+1)}`, and `√(2R-1)/R` falls below this number near `R = 2e^{2(d+1)}`.

**Why it is so.** Let some walkers be in a common subgroup, and take one of smallest rank. Draw its graph, whose closed paths are the elements of the subgroup. If an edge of this graph is used only once by all walkers together, then we can cut it: we lose one walker and one rank, and the others are as dependent as before. In the end each edge is used at least twice. So long edges bring no gain in the rate: one must choose their letters, but one pays for each letter twice. For the rate it is therefore enough to look at small graphs: a bouquet of `i` loops, or a single point. This leaves a competition between `i + 1` walkers on a bouquet of `i` loops, for `i = 0, 1, ..., R - 1`. The point (`i = 0`) needs only one walker, but this walker must come home. The large bouquet needs all walkers, but it is enough that one of the `R` generators is missing in the reduced words of their places. In time a walker is in the subgroup of `R - 1` generators at cost `2R - μ_{R-1}`. For `R ≥ 3` this is `2 - 2/(2R-3)`, a little less than 2, because short excursions are allowed. So `R` walkers pay `2R - 2R/(2R-3)`, which is more than `(√q - 1)² = 2R - 2√q`. In steps the `R` walkers pay a factor of about `(1 - 1/R)^R ≈ 1/e` for each step, for every large `R`, while the way home becomes more and more expensive when `R` grows.

**Check with a program.** For two walkers the probability can be computed exactly, because two elements are dependent if and only if they are in a common cyclic group.

| Steps | rank 2: one at 1 | rank 2: dependent | quotient | rank 3: quotient |
|---|---|---|---|---|
| 8 | 0.0628 | 0.0728 | 1.159 | 1.041 |
| 16 | 0.00942 | 0.00993 | 1.054 | 1.004 |
| 24 | 0.001834 | 0.001865 | 1.017 | 1.0004 |
| 40 | 0.00009574 | 0.00009589 | 1.0016 | 1.0000 |

The numbers in Theorem 3 near the change:

| R | one at 1: `√(2R-1)/R` | subgroup of rank `R - 1`: `M_R` |
|---|---|---|
| 13 | 0.38462 | 0.37026 |
| 14 | 0.37115 | 0.36991 |
| 15 | 0.35901 | 0.36963 |
| 16 | 0.34799 | 0.36940 |

For `R = 14` the two numbers are so close that the limit is reached very slowly: that all walkers end in the subgroup generated by the same `R - 1` free generators is still more likely than that one is at 1 after 3400 steps, but no longer after 3600 steps. For `R = 13` this happens near 200 steps. (That a given generator is never used by anybody has only the probability `(1 - 1/R)^{Rn}`, which is smaller than `M_R^n`. With this event alone the change would come only at `R = 16`. So the short excursions matter for the number 15.) A second program, written independently, took three walkers in rank 3: the probability of "dependent", divided by the probability of "one is at 1", was 1.43, 1.30, 1.18, 1.09 after 4, 6, 8, 10 steps (samples).

**What is known.** The main step, a count of words by the graphs in which they use every edge at least twice, is due to Puder (arXiv:1212.5216, Lemma 4.1 and Proposition 4.3), who does it for one word: the reduced words of length `L` with primitivity rank `i` grow at the rate `w_i`, and without reduction at the rate `μ_i` (exact rates: Theorems 8.2 and 8.5 there). For the passage from reduced words to the walk see also Puder, arXiv:2405.18169, and for proper powers in hyperbolic groups de la Salle, arXiv:2508.05438 (both read only in an abstract). We do Puder's count for several words at once, and then compare the causes. For one random word see also Kapovich (arXiv:2109.09400, read only in an abstract). That a few random words are free generators except with exponentially small probability is well known. We found the exact rates, the single cause and the change at rank 15 nowhere (five searches on 2026-12-16; MathSciNet was not used).

**Open.** In steps and for `R ≥ 15` dependent places can still be a free basis of a subgroup. What is the exact rate for "not a free basis" there? What are the exact rates for surface groups? What is the cause there?
