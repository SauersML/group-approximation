---
rg: 2
id: ising-sweeps-can-be-n-times-slower-than-random
kind: claim
root: true
title: "Ising model: updating the spins in a fixed order can be slower than random updates by a factor of order n, and at most by the order of the largest degree when one starts from all plus"
---

**The question** was asked in Levin, Peres and Wilmer, *Markov Chains and Mixing Times*: Open Problem 5 of the first edition (2009), Question 3 in Section 26.1 of the second (2017), "Systematic updates vs. random updates". The book credits it to nobody else. It has two parts. This page answers part (i), with **no**. Part (ii), whether a sweep can gain more than a logarithm, is `ising-sweeps-gain-at-most-a-logarithm`.

## In plain words

Put a small magnet, up or down, on every vertex of a graph; neighbours like to agree. To simulate this, one redraws one magnet at a time, given its neighbours. Theorems are mostly about choosing the next magnet at random. Programs mostly go through all magnets in a fixed order, again and again. Is the fixed order at most a constant factor slower? No. On the complete bipartite graph at low temperature, going through one side and then the other costs about `n` times more single updates. The reason: to pass from "mostly up" to "mostly down" the system must cross a narrow pass. Random updates stand on the pass and step to either side with equal chance. A sweep that reaches the pass in the middle of one side goes on updating that side, and this always leads back.

## Statement

Let `μ(σ) ∝ exp(β Σ_(xy edge) σ_x σ_y)` on `{-1,1}^V`, `|V| = n`, `β >= 0`, no external field. `P` redraws one uniformly random spin given all others. For an order `α` of the vertices, `P_α` redraws all spins once, in this order. `t_mix = t_mix(1/4)` in total variation from the worst start, and `t_mix^+(ε)` is the time to distance `ε` from the start "all plus".

**Theorem 1.** There is an absolute constant `c > 0` such that for every odd `m`, the complete bipartite graph `K_(m,m)` with `n = 2m` vertices, every `β >= log n`, and the order `α` "left side, then right side",

`n t_mix(P_α) >= c n t_mix(P)`.

So no constant `C` has `n t_mix(P_α) <= C t_mix(P)` for all graphs, temperatures and orders.

**Theorem 2.** There is an absolute constant `C` such that for every graph with largest degree `Δ`, every `β >= 0` and every order `α`,

`n t_mix^+(P_α; 1/4) <= C (Δ + 1) t_mix^+(P; 1/8)`.

In Theorem 1 the slow start may be taken to be "all plus", and there `Δ = n/2`. So from all plus the largest degree is the exact order of the worst loss, and part (i) is true from all plus on graphs of bounded degree, if the accuracy is 1/4 for the sweeps and 1/8 for the random updates.

The proof is in `ising-sweeps-can-be-n-times-slower-than-random-proof`.

## What was known

- For other models a sweep can lose much more or as much: a factor of order `n^2` for the hard-core model on the complete graph (Roberts and Rosenthal 2015; see Gaitonde and Mossel, arXiv:2410.11136), a factor of order `n` for the hard-core model on `K_(m,m)` with the same order "left, then right" (Guo, Kara and Zhang, arXiv:1705.05154, Example 11). The last paper cites the book's question and says that for the Ising model a comparison "remains elusive". Theorem 1 is the Ising version of their example. Its proof differs, because here the pass is an energy barrier.
- Guo, Kara and Zhang also prove `t_rel(P_α) <= t_rel(P)` for layered sweeps on bipartite graphs. So for relaxation times the factor `n` of Theorem 1 cannot be exceeded there.
- Theorem 2 is an application of the censoring inequality of Peres and Winkler (arXiv:1112.0603), who compare odd-even sweeps with random updates in this way.
- For the complete graph both ways take the same order of time at high temperature.

We found no earlier answer to part (i) for the Ising model (searches on 17 December 2026). The proofs were written by an AI agent and read line by line by a second one, who found them correct. No human expert has looked at them.

## Remarks

- The order matters. On the same `K_(m,m)`, taking vertices from the two sides in turn does not have this defect.
- Low temperature is needed for this example: the loss comes from the fact that at the pass every further update of the same side goes back with probability close to 1.

## Attempts

- 17 December 2026: `K_(m,m)` with `m` even loses only a factor of order `sqrt(n)`: there the sums of both sides can vanish and the pass is wide. With `m` odd they cannot, and the factor is `n`.
