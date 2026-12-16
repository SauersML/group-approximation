---
rg: 2
id: amalgams-of-symmetric-groups-need-not-embed
kind: claim
title: "Let S be the group of all permutations of the natural numbers and B a subgroup that is not a Borel set: the amalgamated free product of two copies of S over B does not embed in S, which answers Bergman's question 21.15 in the Kourovka Notebook (Corson)"
---
**Source.** Samuel M. Corson, [*Kourovka Notebook Problem 21.15*](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/03/solution-of-21.15.pdf), 2026; the Notebook dates the letter 26 January 2026.

**Status.** A note. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.15 as solved by it and prints the short form of the proof. The route below writes it out. It uses the theorem of A. S. Kechris and C. Rosendal that every homomorphism from `S` to a separable completely metrizable group is continuous.

## Statement

Let `S` be the group of all permutations of a countably infinite set `Ω`, with the topology of pointwise convergence.

**Theorem.** Let `B` be a subgroup of `S` that is not a Borel set. Then there is no injective homomorphism from the amalgamated free product `S *_B S` to `S`. Such subgroups `B` exist.

The homomorphism is not assumed to be the identity on `B` or to respect a topology.

## What it answers

Problem 21.15 (G. M. Bergman): for an infinite set `Ω` and a subgroup `B` of its symmetric group `S`, does the group `S *_B S` always embed in `S`? No: for countably infinite `Ω` it fails for every `B` that is not a Borel set. The source does not treat uncountable `Ω`.
