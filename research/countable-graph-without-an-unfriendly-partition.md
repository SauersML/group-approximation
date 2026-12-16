---
rg: 2
id: countable-graph-without-an-unfriendly-partition
kind: claim
title: "Some countable graph has no unfriendly partition: for every colouring with two colours some vertex has fewer neighbours of the other colour than of its own (Ouborny)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jan Ouborny, [*A countable graph without an unfriendly partition*](https://arxiv.org/abs/2612.22819), arXiv 2612.22819v1, 14 December 2026, Theorem 1.1.

**Statement.** A partition of the vertices of a graph into two classes is unfriendly if every vertex has at least as many neighbours in the other class as in its own, in the sense of cardinal numbers. There is a countable graph without such a partition. It can be chosen such that the vertices of infinite degree are pairwise not adjacent and such that the vertices of finite degree span a disjoint union of finite trees.

**The question it answers.** Every finite graph has an unfriendly partition. Cowan and Emerson conjectured it for all graphs; Shelah and Milner gave uncountable counterexamples, and the countable case was known as the Unfriendly Partition Conjecture. By the paper Jun Le Goh released a Lean formalization of a different countable counterexample on 5 December 2026; the two were found independently.

**What it gives us.** No page here uses it yet.
