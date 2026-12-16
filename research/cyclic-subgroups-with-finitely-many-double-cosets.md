---
rg: 2
id: cyclic-subgroups-with-finitely-many-double-cosets
kind: claim
title: "If a group G is a union of finitely many double cosets CgC of a cyclic subgroup C, then C has finite index in G: Dunwoody's conjecture, Kourovka 17.68 and 12.62 (Muliarchyk)"
distinct_from:
  closed-mcg-pair-orbit-finite-actions-have-large-stabilizers: that excludes virtually infinite cyclic stabilizers, among others, in actions of mapping class groups with finitely many orbits of pairs; this excludes virtually cyclic stabilizers of infinite orbits for every group.
  finite-bi-index-forces-finite-index-in-metabelian-groups: that treats all subgroups in some classes of soluble groups; this treats cyclic subgroups in all groups.
---
**Source.** Kyrylo Muliarchyk, *Cyclic subgroups with finitely many double cosets*, preprint, December 2026, <https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/17_68.pdf>, Theorem 1 and Corollaries 2 and 3. The author says that ChatGPT (Codex) was used to develop and check the arguments and to prepare the manuscript.

**Status.** The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problems 17.68 and 12.62 as solved by this preprint. The proof is short; the route below writes it out in our words.

## Statement

**Theorem.** Let `C` be a cyclic subgroup of a group `G`. If `G` is the union of finitely many double cosets `C g C`, then `C` has finite index in `G`.

**Corollary 1.** The same holds for every virtually cyclic subgroup `H`. For let `C ≤ H` be cyclic of index `e`. Every double coset of `H` is the union of at most `e^2` double cosets of `C`. So `C` has finite index in `G`, and then so has `H`.

**Corollary 2.** Let `G` act on a set with finitely many orbits of ordered pairs. Then no point of an infinite orbit has a virtually cyclic stabilizer. For the orbits of pairs from the orbit `G/H` correspond to the double cosets of `H`.

So the point stabilizers of a transitive type (A) action on an infinite set, as in `fp-simple-type-a-actions-iff-finite-bi-index-subgroups`, are never virtually cyclic.

## What it answers

- Problem 17.68 (V. D. Mazurov): if `C` and `F` are cyclic subgroups, `F` is finite and `G = CFC`, is the index of `C` finite? Yes.
- Problem 12.62 (P. M. Neumann): is there an infinite primitive Frobenius group with cyclic point stabilizers that have only finitely many orbits? No, by Corollary 2; neither primitivity nor the Frobenius property is needed.
- By the source E. Jabara attributes the conjecture to M. J. Dunwoody. G. A. Niblo proved it for residually finite and for word-hyperbolic groups, and Jabara for several classes, among them the hyperabelian and the linear groups.
