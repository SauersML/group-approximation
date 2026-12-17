---
rg: 2
id: sweeps-with-few-layers-gain-at-most-a-logarithm-proof
kind: route
title: "Random updates contain k sweeps as soon as every dependency chain of length kD has been run through; censoring compares the two"
target: sweeps-with-few-layers-gain-at-most-a-logarithm
requires: []
---

Notation as on the page of the claim.

# Tools

**Censoring** (Peres and Winkler, arXiv:1112.0603). Start from all plus and update at given vertices `v_1, ..., v_T`. The law obtained has an increasing density with respect to `μ`. Leaving out some of the updates gives a law that is stochastically larger.

**Exchange.** Updates at two different vertices that are not adjacent commute, because the conditional law at `v` depends only on the neighbours of `v`.

# Random updates contain `k` sweeps

Let `W` be the word of `k` sweeps. Its letters are the pairs `(j, v)`, `j = 1, ..., k`, `v` in `V`, in the order of `W`. Call a letter an *ancestor* of a later letter if their vertices are equal or adjacent. For a letter `(j, v)` and each `u` that is equal or adjacent to `v`, consider the last letter with vertex `u` before `(j, v)`, if there is one. These are the *parents* of `(j, v)`; there are at most `Δ + 1`.

Let `w_1, w_2, ...` be independent uniform vertices. Define times `τ` letter by letter in the order of `W`: `τ(j, v)` is the first time after the times of all its parents at which `v` is chosen (the first time at all, if there are no parents). Since the letters with the same vertex `u` form a chain of parents, `τ(j, v)` is later than the times of all ancestors.

If all `τ` are at most `T`, then the updates at the times `τ`, in the order of time, contain the letters of `W`, each once, and any two letters with equal or adjacent vertices stand in the same order as in `W`. So this word can be turned into `W` by exchanging neighbouring letters whose updates commute. Indeed, no letter with an equal or adjacent vertex stands before the first letter of `W`, so this letter can be moved to the front. Then go on with the rest. It gives the same operator as `W`.

**Claim.** If `T >= 8 n ( k D log(Δ+1) + log(n/δ) )`, then all `τ` are at most `T` with probability at least `1 - δ`.

*Proof.* Since `(j, v)` is an ancestor of `(k, v)`, it is enough to look at the `n` letters `(k, v)`. The first time after `max(s, s')` at which `v` is chosen is the maximum of the first such times after `s` and after `s'`. So `τ(k, v)` is the maximum, over all sequences of letters `e_1, ..., e_L = (k, v)` in which `e_1` has no parents and each `e_i` is a parent of `e_(i+1)`, of the time at which the vertices of `e_1, ..., e_L` have been chosen one after the other: wait for the first vertex, then for the second, and so on.

Along such a sequence the number `j` of the sweep never falls, so the letters of one sweep stand next to each other. They belong to different vertices, each adjacent to the next, which `α` visits in this order. So there are at most `D` of them, and `L <= k D`. Going back from `(k, v)`, there are at most `Δ + 1` choices in each step. Counting a sequence that ends early only once, there are at most `(Δ+1)^(kD)` sequences for each `v`.

For one sequence, the vertex waited for is chosen with probability `1/n` in each step. So the waiting is not finished at time `T` only if a binomial variable with parameters `T, 1/n` is less than `L <= k D`. As `T >= 8 n k D log 2 >= 2 n k D`, this is less than half its mean, which has probability at most `e^(-T/(8n))`. Altogether the probability that some `τ` is larger than `T` is at most `n (Δ+1)^(kD) e^(-T/(8n)) <= δ`. QED

# Part (a)

Let `k = t^+(P_α; ε)` and let `T` be the right side of (a), rounded up. If `k = 0` the claim is trivial, because the distance does not grow. Let `ν` be the law after `T` random updates from all plus, and `B` the set where `ν/μ >= 1`. `ν` is the mean over the words `w` of the laws `ν_w` after the updates `w`, so its density is increasing, `B` is an up-set, and the distance of `ν` from `μ` is `ν(B) - μ(B)`. If `w` contains `k` sweeps in the sense above, censoring gives `ν_w(B) <= ν_α(B)`, where `ν_α` is the law after `k` sweeps from all plus. For the other words, of total probability at most `δ`, use `ν_w(B) <= 1`. So

`ν(B) - μ(B) <= ν_α(B) - μ(B) + δ <= ε + δ`. QED

# Part (b)

Let `ε = δ = 1/(16n)`. For the largest distance `d` from equilibrium over all starts, `d(j t) <= (2 d(t))^j`. So `t^+(P_α; ε) <= ceil(log_2(16n)) t_mix(P_α)`, and by (a) after

`T = 8 n ( D log(Δ+1) ceil(log_2(16n)) t_mix(P_α) + log(16 n^2) )`

(rounded up) random updates the law from all plus has distance at most `1/(8n)` from `μ`. With plus and minus exchanged, the same holds from all minus. `M = Σ_v σ_v` takes values between `-n` and `n`, so its means under these laws differ from its mean under `μ` by at most `2n/(8n) = 1/4` each. Run the chains `X^+` and `X^-` from all plus and all minus with the same random choices so that `X^+ >= X^-`, and all other starts between them. The distance from every start at time `T` is at most

`Pr(X^+ ≠ X^-) <= (1/2) (E M(X^+) - E M(X^-)) <= 1/4`.

So `t_mix(P) <= T`. As `D >= 1`, `t_mix(P_α) >= 1` and `log(Δ+1) >= log 2`, this is at most `C D log(Δ+1) log(2n) n t_mix(P_α)`. QED

# Random orders

The expected number of paths `v_1, ..., v_L` in `G` that a uniformly random order visits in this order is at most `n Δ^(L-1)/L! <= n (e Δ/L)^L`. For `L >= e^2 Δ` this is at most `n e^(-L)`, and if also `L >= 2 log n`, at most `1/n`. Take for `L` the larger of the two bounds, rounded up. Then with probability at least `1 - 1/n` there is no such path with `L` vertices, so `D <= L - 1 < e^2 Δ + 2 log n`.
