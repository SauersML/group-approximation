---
rg: 2
id: sweeps-with-few-layers-gain-at-most-a-logarithm
kind: claim
title: "On graphs of bounded degree, a fixed order of updates with boundedly many layers is faster than random updates by at most a factor of order log n, for every monotone system"
---

**A written proof exists; nobody but its author has read it:** `research/artifacts/drafts-1217/sweeps-with-few-layers-gain-at-most-a-logarithm-draft.md`.

## In plain words

To simulate a system of spins one can redraw a random spin again and again, or go through all spins in a fixed order. Can a clever order be much faster? What a fixed order can do and random choice cannot is to carry news along a long path in one sweep: if the path is visited from left to right, the last spin already feels the first one. If the order has only few layers, there are no such paths, and the gain is at most a logarithm.

## Statement

Let `G = (V, E)` be a graph with `n` vertices and largest degree `Δ >= 1`. Let `μ` be a distribution on `{-1,1}^V` with all probabilities positive, such that the conditional law of `σ_v` depends only on the neighbours of `v`, and monotone: the conditional probability of `+1` never decreases if neighbours are changed from `-1` to `+1`. An example is every ferromagnetic Ising model on `G`, with any couplings and fields. `P` redraws one uniformly random spin, `P_α` redraws all spins once in the order `α`.

The **number of layers** `D = D(α)` is the largest number of vertices on a path `v_1, v_2, ..., v_D` in `G` that `α` visits in this order. For the order "one colour class after the other" of a proper colouring, `D` is at most the number of colours.

`t^+(·; ε)` is the time to distance `ε` from the start "all plus", `t_mix` the time to distance 1/4 from the worst start.

**Theorem.** (a) For all `ε, δ > 0` with `ε + δ < 1`,

`t^+(P; ε + δ) <= 8 n ( D log(Δ+1) · t^+(P_α; ε) + log(n/δ) )`, rounded up.

(b) There is an absolute constant `C` such that `t_mix(P) <= C D log(Δ+1) · log(2n) · n t_mix(P_α)`.

**What this says about the question of Levin, Peres and Wilmer** (`ising-sweeps-gain-at-most-a-logarithm`). The answer is yes for families of graphs of bounded degree and orders with a bounded number of layers. From the start "all plus" it is yes, with accuracy 3/16 for the sweeps and 1/4 for the random updates, as long as `D log(Δ+1) <= C log n`. For graphs of bounded degree this is the case for almost every order: a uniformly random order has `D <= e^2 Δ + 2 log n` with probability at least `1 - 1/n`.

Some condition on the order is needed at this generality: for a path with a field, visited from one end to the other, `D = n`, and the sweep wins by a factor of order `n` (item 5 of the page named above).

## What was known

The method is that of Peres and Winkler, *Can extra updates delay mixing?* (arXiv:1112.0603), who treat the odd-even order on bipartite graphs, where `D = 2`. We found no earlier statement for general orders in a short search on 17 December 2026, and do not claim that it is new.
