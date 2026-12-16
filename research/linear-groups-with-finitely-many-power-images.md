---
rg: 2
id: linear-groups-with-finitely-many-power-images
kind: claim
title: "Reported: a subgroup G of GL_n(k), k finitely generated over Q, has only finitely many sets {g^m : g in G} if and only if G = N ⋊ F with F finite and N a uniquely divisible group of unipotent matrices; this gives the answer yes to Kourovka 21.40 (Jiang)"
distinct_from:
  nilradical-kourovka-21-40: that is about finitely many automorphism orbits, over Q and over number fields, with a bound for the index; this characterizes the larger class with finitely many power sets, over finitely generated fields.
---
**Source.** Zhexin Jiang, *Finite power-image families and automorphism actions in linear groups*, [arXiv:2610.23373v1](https://arxiv.org/abs/2610.23373v1), 16 October 2026, Theorems A and B and Corollary 1.3. The author says that a language model suggested Example 5.1 and that AI tools were used to check references, proofs and grammar, and that the results and arguments are the author's own.

**Status.** Reported; a preprint. We have not checked the proof. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.40 as solved by it. It also names two unverified AI solutions of September 2026, by Achyuth Jayadevan and by M. Kinyon and J. Urban. By the source both prove that a subgroup of `GL_n(Q)` with finitely many automorphism orbits has a torsion-free nilpotent normal subgroup of finite index.

## Statement

For a group `G` and `m ≥ 1` let `P_m(G) = {g^m : g ∈ G}`. A group is *uniquely divisible* if for every `g` and every `m ≥ 1` the equation `x^m = g` has exactly one solution.

**Theorem A.** Let `k` be a finitely generated field extension of `Q` and `G` a subgroup of `GL_n(k)`. There are only finitely many different sets `P_m(G)` if and only if `G = N ⋊ F` with `F` finite and `N` a uniquely divisible subgroup that consists of unipotent matrices. In this case `N` is the set of all unipotent elements of `G`. It is nilpotent of class at most `n - 1`, and it is the intersection of all normal subgroups of finite index of `G`. The number of different sets `P_m(G)` is the number of divisors of the exponent of `G/N`.

**Theorem B.** Let `G` be a subgroup of `GL_n(Q)`, and suppose that some virtually nilpotent group of automorphisms of `G` has only finitely many orbits on `G`. Then `G` is isomorphic to `Q^d ⋊ F` with `d` finite and `F` a finite group.

## What it answers

Problem 21.40 (A. Dantas, E. de Melo): is a subgroup of `GL_n(Q)` with finitely many orbits under its automorphism group virtually soluble? If Theorem A holds, yes, and even virtually nilpotent: every `P_m(G)` is a union of automorphism orbits, so there are only finitely many such sets.

By the source solubility of the acting group is not enough in Theorem B: a metabelian group of automorphisms has five orbits on the Heisenberg group over `Q`.

The answer to 21.40 with a Lean proof is on `nilradical-kourovka-21-40`.
