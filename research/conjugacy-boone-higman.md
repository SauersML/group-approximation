---
rg: 2
id: conjugacy-boone-higman
kind: claim
root: true
title: Every finitely generated group with solvable conjugacy problem embeds in a finitely presented simple group with solvable conjugacy problem
distinct_from:
  boone-higman-conjecture: that is the statement with the word problem in both places.
  one-element-of-2v-has-undecidable-conjugacy-class: that shows that the known universal hosts do not have solvable conjugacy problem.
---

**OPEN.** Let `G` be a finitely generated group with solvable conjugacy problem. Is `G` a subgroup of a finitely presented
simple group with solvable conjugacy problem?

**Why not start from the word problem.** One cannot ask this for all groups with solvable word problem. A. Darbinyan, *Groups
with decidable word problem that do not embed in groups with decidable conjugacy problem*,
[arXiv:1708.09047](https://arxiv.org/abs/1708.09047), Invent. Math. 224 (2021), 987--997, Theorem 1, constructs a finitely
generated torsion-free group with solvable word problem that embeds in no finitely generated group with solvable conjugacy
problem. The converse direction fails too: solvability of the conjugacy problem does not pass to subgroups in general. So a
positive answer would not be an exact description of the subgroups.

**What is known.**

- Without simplicity the answer is yes: A. Olshanskii and M. Sapir, *Subgroups of finitely presented groups with solvable
  conjugacy problem*, [arXiv:math/0405337](https://arxiv.org/abs/math/0405337), Theorem 3.

- Some infinite finitely presented simple groups have solvable conjugacy problem, for example Thompson's group `V` (Higman).
  So the finitely generated subgroups of `V` satisfy the statement.

- G. S. Sacerdote, *The Boone--Higman theorem and the conjugacy problem*, J. Algebra 49 (1977), 212--221, treats a variant of
  the Boone--Higman theorem for this problem. We could not read it, so its exact statement is not recorded here.

**Searches.** On 2026-12-15 we searched this graph and the web. We found neither the question nor an answer.

## Attempts

**1. Twisted Brin--Thompson groups `SV_A`.** These are the hosts in all known general theorems of Boone--Higman type. If `S`
has at least two elements and `SV_A` is finitely generated, its conjugacy problem is unsolvable. This follows from Salo,
arXiv:2610.11124, and from `one-element-of-2v-has-undecidable-conjugacy-class`. The step that breaks is the presence of a
second coordinate: `2V` contains the moves of reversible Turing machines, and conjugacy sees whether all their orbits are
finite. *What would revive it:* hosts that act on the Cantor space with one-dimensional dynamics, like `V`, or simple groups
of another kind, such as lattices in products of trees.
