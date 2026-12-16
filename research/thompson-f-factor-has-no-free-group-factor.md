---
rg: 2
id: thompson-f-factor-has-no-free-group-factor
kind: claim
title: "The group factor of Thompson's group F contains no copy of the free group factor (Jiang and Wu)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Baojie Jiang and Wenming Wu, [*Thompson's group factor and the von Neumann–Day problem*](https://arxiv.org/abs/2612.20580), arXiv 2612.20580v1, 13 December 2026, Theorems A and C.

**Statement.** Let `F` be Thompson's group.
1. For every `d ≥ 1` the only `*`-homomorphism from the reduced C*-algebra of the free group `F_2` to the `d × d` matrices over `L(F)` is zero. So no corner of such a matrix algebra contains a copy of the free group factor `L(F_2)`.
2. Let `F` act on `Y_0^D` by permuting the coordinates, where `D` is the set of dyadic rationals in `(0, 1)` and `Y_0` is a nontrivial standard probability space. This action is essentially free and ergodic, and its orbit relation is not amenable. On no set of positive measure does this relation contain the orbit relation of an essentially free action of the group `F_2` that preserves the measure. All its countable measured subrelations, also on subsets of positive measure, have cost at most 1, and the treeable ones are hyperfinite.

**The question it answers.** Popa's von Neumann–Day problem for finite factors: does every nonamenable factor of type II_1 contain `L(F_2)`? No. Part 2 answers questions of Gaboriau, and of Gaboriau and Lyons, on treeable subrelations, also with no.

**What it gives us.** Part 1 does not use that `F` is not amenable. That `F` is not amenable (`thompson-f-is-not-amenable`) makes it a counterexample. For orbit relations, nonamenability does not give a nonamenable treeable subrelation. The authors point out that `L(F)` is a McDuff factor, so this example says nothing about factors without property Gamma.
