---
rg: 2
id: small-disjoint-sets-need-not-be-separated
kind: claim
title: "In the group of all permutations of the natural numbers there are disjoint countable sets A and B such that XAX meets B for every symmetric set X that contains 1 and at least one more element: Kourovka 17.102 has the answer no (Wan)"
---
**Source.** Suhui Wan, *Separability of subsets in infinite groups*, [arXiv:2608.00504v3](https://arxiv.org/abs/2608.00504v3), 5 October 2026, Theorem 1.1 and Section 3. The author says that this construction and its proof are the author's own, that other examples and one further statement in the paper came from language models, and that the author checked all of it.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 17.102 as solved by it. The route below writes the proof out in our words.

## Statement

Let `S` be the group of all permutations of `N = {1, 2, 3, ...}`.

**Theorem.** There are disjoint countable subsets `A` and `B` of `S` such that `XAX ∩ B ≠ ∅` for every subset `X` of `S` with `1 ∈ X`, `X = X^-1` and `X ≠ {1}`.

## What it answers

Two subsets `A` and `B` of an infinite group `G` are *separated* if there is an infinite subset `X = X^-1` of `G` with `1 ∈ X` and `XAX ∩ B = ∅`. Problem 17.102 (I. V. Protasov) asks whether any two disjoint subsets with fewer elements than `G` are separated. No: `S` is uncountable, and `A` and `B` are countable. By the problem the answer is yes if `A` and `B` are finite, or if `G` is abelian.
