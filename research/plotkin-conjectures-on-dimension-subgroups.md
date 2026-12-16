---
rg: 2
id: plotkin-conjectures-on-dimension-subgroups
kind: claim
title: "For every group G the dimension subgroup D_m(G) lies in γ_(c+1)(G) for m = ⌊(c+1)^2/4⌋ + 1, and the quotients D_n/γ_n are exactly the abelian groups killed by lcm(1, ..., n-2) (Tursunbaev)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Artur Tursunbaev, [*Plotkin's conjectures and the classification of dimension quotients*](https://arxiv.org/abs/2612.21283), arXiv 2612.21283v2, 15 December 2026, Theorems 1.1, 1.2 and 11.1 and Corollary 1.3.

**Statement.** For a group `G` let `Δ` be the augmentation ideal of `Z[G]`, let `D_n(G) = G ∩ (1 + Δ^n)` be the `n`-th dimension subgroup and `γ_n(G)` the `n`-th term of the lower central series.
1. For every `c ≥ 1` and every group `G` one has `D_m(G) ⊆ γ_(c+1)(G)` with `m = ⌊(c+1)^2/4⌋ + 1`. So the intersection of all `D_n(G)` equals the intersection of all `γ_n(G)`.
2. Let `n ≥ 3`. An abelian group `A` is isomorphic to `D_n(G)/γ_n(G)` for some group `G` if and only if `lcm(1, ..., n-2)` kills `A`. If `A` is finite, `G` can be finite.
3. For metabelian `G` every quotient `D_n(G)/γ_n(G)` has exponent at most two.
4. Let `f(c)` be the largest `n` for which some nilpotent group of class `c` has `D_n ≠ 1`. Then `f(3) = 4`, `f(2p - 1) = p^2` for every prime `p`, and `f(c)` is asymptotic to `c^2/4`.
The analogues of 1, 2 and 4 hold for Lie rings.

**The question it answers.** Part 1 contains both conjectures of Plotkin from 1973. Part 4 with a formula for a second function solves Problem 16.66 of the Kourovka Notebook (Mikhailov and Passi). Part 1 with `c = 3` says `D_5(G) ⊆ γ_4(G)`, which answers Problem 20.84 (Rips): no nilpotent group of class 3 has a nontrivial fifth dimension subgroup. For 20.84 the paper names an earlier answer on GitHub, "Fifth Dimension Subgroup", 2026.

**What it gives us.** It answers the question that `fifth-dimension-subgroup-and-exponent-three` had left open.
