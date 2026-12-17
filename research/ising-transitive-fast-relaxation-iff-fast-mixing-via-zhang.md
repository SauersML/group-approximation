---
rg: 2
id: ising-transitive-fast-relaxation-iff-fast-mixing-via-zhang
kind: route
title: "Zhang: start from all plus, keep each spin only with probability 1/(2χ) per round, and show by a tilt that the magnetization survives a constant times log n rounds"
target: ising-transitive-fast-relaxation-iff-fast-mixing
requires: []
---

**By citation, with one reading.** Shuo Zhang, *Relaxation time and mixing time of Ising Glauber dynamics on vertex-transitive graphs*, version 1.2, 11 December 2026, https://github.com/SRestia/lpw-q4-ising-transitive, DOI 10.5281/zenodo.25063356. What follows is a digest in our own words. The proof, its ideas and its constants are the paper's. Numbers in brackets are those of the paper.

We use continuous time: every spin is redrawn at rate 1. So `t_rel = n t_rel^c`, and the mixing times are compared in [6.2]. `Σ_xy = E[σ_x σ_y]` is the matrix of correlations and `M = Σ σ_x`. On a transitive graph all row sums of `Σ` are `χ`, and `Var M = nχ`.

## Upper bounds

- **1 implies 3.** Testing the gap on `M` gives `t_rel^c >= χ` [3.1].
- **3 bounds `β d`.** Correlations along an edge or a path are at least those of the edge or path alone. So `χ >= 1 + d tanh β`, and `χ` is at least `Σ_k (tanh β)^k`, with `k` from 0 to the diameter. On a large connected transitive graph a bound on `χ` then bounds `β d` [7.1].
- **3 implies 1 and 2.** A theorem of Bauerschmidt and Dagallier bounds the log-Sobolev constant by `χ` and `β d` alone. Hypercontractivity gives `t_mix^c = O(log n)` [4.9].

## Lower bound: 2 implies 3

General facts give `t_mix^c >= χ log 2` [5.1]. So 2 gives `χ = O(log n)`, and then `1 + β d = O((log n)^2)` [15.1]. What is left is the case in which `χ` grows, but slowly.

**Step 1: a simpler chain.** Put `p = 1/(2χ)` and cut time into rounds of length `log(2χ)`. In one round a spin is not touched with probability `p`. By the censoring inequality of Peres and Winkler, extra redraws can only lower the law that starts from all plus. So insert so many that at the end of each round all touched spins are in equilibrium given the untouched ones. This is the chain `Q`: keep a random set of spins, each with probability `p`, and draw all others from `μ` given the kept ones. After `k` rounds the true dynamics lies above `Q^k` [11.2].

**Step 2: small variance.** By an inequality of Ding, Song and Sun, changing one kept spin moves the mean of `σ_y` by at most `2Σ_xy`, whatever the other kept spins are. So one step of `Q` multiplies Lipschitz constants by at most `pχ = 1/2`. It follows that `M` has variance at most `4nχ` after any number of steps, from any start [11.3].

**Step 3: large mean.** Let `μ_h` be `μ` tilted by `e^(hM)`, and `Φ(h) = μ_h(Q^k M)`. This is at most the value of `Q^k M` at all plus, because `Q^k M` is increasing. Now `Φ(0) = 0`, and `Φ'(0) = <M, Q^k M> >= nχ 3^(-k)`. The last bound comes from the best linear guess of `M` from the kept spins, and from convexity of `λ -> λ^k` on the spectrum of `Q` [11.4]. If `|Φ''| <= n L_k` for all `h`, the best choice of `h` gives

`(Q^k M)(all plus) >= n (χ 3^(-k))^2 / (2 L_k)`.

**Step 4: the curvature.** This is the heart of the paper: `L_k = 32 k^2 (k+1) (1 + 2βd)^2 χ^5` works, for all `n` and `h` [13.1].

- *One spin.* Let `Θ_x` be half the log-odds of `σ_x` in any induced subgraph with any fields. Removing `x` writes `Θ_x` as its field plus `Σ F(Θ_w)` over the neighbours `w` of `x`, with `F(s) = artanh(tanh β tanh s)`. The function `F` satisfies `|F''| <= 2F'`. Iterate along the tree of removals. The second derivative of `Θ_x` in the fields at `i` and `j` is a sum over a node `z` where two influences meet. The first derivatives again bound all pieces: `|∂_i ∂_j Θ_x| <= 2 Σ_z Σ_xz Σ_zi Σ_zj` [10.2].
- *All rounds.* Draw the kept spins of all rounds one after the other, each from its conditional probability. Remove them again one by one, last one first. This bounds `Φ''` by a sum over histories: a trunk from the output to a vertex `z`, and two branches from `z` back to the field. No label occurs twice in a history, so averaging over the random sets gives a factor `p` per label. Then every step has total weight at most `pχ = 1/2`. A history can go back a round at most `k` times, so the sum is polynomial in `k` and does not depend on `n` [13.2 to 13.5].

**Step 5: end.** The mean is at least `n 9^(-k)` divided by a polynomial in `k`, `χ` and `1 + βd`. The standard deviation is at most `2 √(nχ)`, and `√(nχ)` in equilibrium. By Chebyshev's inequality the chain is far from equilibrium as long as `81^k` is at most `n^(1-ε)`. That allows `k` close to `log n / log 81`, and each round lasts `log(2χ)`. So `t_mix^c >= (1/2 - o(1)) (log(2χ)/log 9) log n` [14.2, 14.3]. If `χ` were not bounded, this would contradict 2. QED

## What we checked

One AI agent read the paper from its TeX source on 16 December 2026 and followed every step.

- **By hand:** the identities for `F`, the telescoping of the cavity formula and the second derivative along the tree; the two product rules in [13.2]; that the two branches of a history never share a label, on which the factor `p` per label depends; `Σ_l C(l,d) 2^(-l) = 2` and the count of paths; the constants 32, 64 and `2^19`; [7.1], [15.1] and the passage between the two clocks.
- **At the source:** Theorem 1.1 of Ding, Song and Sun (arXiv:2107.09243) and Theorem 1.1 of Bauerschmidt and Dagallier (arXiv:2202.02301). Both say what the paper uses. Their proofs were not read.
- **Taken as known:** the inequalities of Griffiths, FKG, Holley, Strassen and Efron–Stein, and hypercontractivity after Diaconis and Saloff-Coste.
- **A plausibility test:** for `β = 0` the bound is `log 2 · log n / log 81`, about `0.16 log n`, below the true `(1/2) log n`.

No error was found. No computer check was made.
