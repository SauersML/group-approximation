---
rg: 2
id: relatively-convex-subgroups-of-bounded-bijections
kind: claim
title: "Reported: in the group of increasing bijections of Q with bounded displacement a subgroup is convex for some right order if and only if it is closed under roots; the lattice of these subgroups is distributive and not a chain: Kourovka 21.148 has the answer no (Muliarchyk)"
---
**Source.** Kyrylo Muliarchyk, [*A counterexample to Problem 21.148 in the Kourovka Notebook*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka_21.148_solution.pdf), 2026, Theorem 1.1. The author says that the work was carried out with assistance from ChatGPT.

**Status.** Reported; a note. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.148 as solved by it. We have not checked the proof.

## Statement

A *right order* on a group is a total order with `a < b ⇒ ac < bc`. A subgroup of a group that has a right order is *right-relatively convex* if it is convex for some right order of the group. A subgroup `H` is *isolated* if `g^n ∈ H` with `n ≥ 1` implies `g ∈ H`.

**Theorem.** Let `W` be the group of all increasing bijections `g` of `Q` for which `|g(q) - q|` is bounded. Then `W` has a right order. For a subgroup of `W` the following are equivalent: it is right-relatively convex; it is isolated; it is convex and closed under maximum and minimum for the pointwise order. The lattice of these subgroups is distributive, and it is not a chain.

By the source two such subgroups that are not contained in each other are the group of all `g ∈ W` that are the identity near `+∞` and the group of all `g ∈ W` that are the identity near `-∞`.

## What it answers

Problem 21.148 (V. M. Kopytov, N. Ya. Medvedev; entered by A. V. Zenkov): is the lattice of right-relatively convex subgroups of a group with a right order distributive if and only if it is a chain? If the theorem holds, no.
