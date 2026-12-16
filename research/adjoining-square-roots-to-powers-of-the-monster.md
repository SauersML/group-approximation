---
rg: 2
id: adjoining-square-roots-to-powers-of-the-monster
kind: claim
title: "Reported: the smallest finite overgroup of a direct power G of the Monster in which every element of G is a square has order 2|G|^2: Kourovka 18.46 (Muliarchyk)"
---
**Source.** Kyrylo Muliarchyk, *Sharp bounds for adjoining square roots to finite groups*, [note on the web page of the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/18_46.pdf), December 2026, Theorem 1 and Proposition 5. The author says that ChatGPT (Codex) was used to develop and check the arguments and to prepare the manuscript.

**Status.** Reported; a note. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 18.46 as solved by it. We have not checked the proof. By the source it uses the classification of finite simple groups.

## Statement

For a finite group `G` let `R(G)` be the least order of a finite group that contains `G` and in which every element of `G` is a square.

**Theorem.** Let `M` be the Monster and `n ≥ 1`. Then `R(M^n) = 2|M|^(2n)`. Also `R(D) = 128 = 2|D|²` for the dihedral group `D` of order 8. By the source this value was reported before by Claude Fable 5.1, M. Kinyon and J. Urban (September 2026), from an enumeration in GAP; the note gives a direct proof.

The upper bound `R(G) ≤ 2|G|²` holds for every `G`: embed `G` diagonally in the semidirect product of `G × G` and the group `⟨τ⟩` of order 2 that exchanges the factors; then `((g, 1)τ)² = (g, g)`. By the source this is a construction of F. Levin.

## What it answers

Problem 18.46 (Ant. A. Klyachko): is the estimate `R(G) ≤ 2|G|²` sharp? If the theorem holds, yes, for groups of arbitrarily large order.
