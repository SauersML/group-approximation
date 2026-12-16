---
rg: 2
id: top-imitation-degree-is-never-decidable
kind: claim
title: The groups of greatest imitation degree are the locally universal ones, none has solvable word problem, and above every group with solvable word problem there is a strictly higher one of the same kind
distinct_from:
  local-approximation-properties-are-decided-by-ec-groups: that says that existentially closed groups decide approximation properties; this describes exactly which groups can imitate all others, and shows that they are never decidable.
  existentially-closed-groups-contain-every-finite-table: that is used here for the existence of a greatest degree; here a group that imitates all others, even with a small share, is shown to contain every finite table, and the degrees of groups with solvable word problem are compared.
  computable-groups-have-no-locally-universal-group-factor: that is about group von Neumann algebras and rests on a deep theorem; this is about groups and elementary.
  common-decidable-hosts-iff-uniform-word-problem: that is about subgroups of one group with solvable word problem; this is about the weaker relation of being imitated.
---

Notation as in `imitation-order-carries-the-sofic-radical`. All groups are countable.

**Theorem.**
1. For a group `H` the following are equivalent: every group is below `H`; every group is below `H` in one piece; every finite piece of the multiplication table of every group occurs in `H`. Such groups exist, also finitely presented ones: every finitely presented group that contains all finitely presented groups (Higman), and every existentially closed group.
2. A group with solvable word problem never has this property.
3. For every group `H` with solvable word problem there is a group `H'` with solvable word problem, finitely generated if `H` is, that is strictly above `H` for both relations. So among the groups with solvable word problem no degree is maximal.

So there is a greatest degree, unlike for the Turing degrees, and groups that a machine can handle never reach it.

**Consequences.** A group is not at the top if it satisfies a nontrivial law, or any quasi-identity that fails in some group; so torsion-free groups are not at the top.

**What is known.** Groups that contain every finite table, or equivalently have every group in an ultrapower, are called *locally universal*: I. Goldbring, *On the nonexistence of Folner sets*, arXiv:1901.02445, Section 2.1, where existentially closed groups are shown to be locally universal. Part 2 is close to C. F. Miller III, *Decision problems for groups: survey and reflections*, Corollary 3.14: a finitely
presented group that contains every finitely presented group with solvable word problem has unsolvable word problem. Existentially closed groups were known not to be computable (see also `local-approximation-properties-are-decided-by-ec-groups`). We did not find in print that a group above all others for the weak relation `<=` is locally universal, nor part 3.

**A remark on two printed questions.** Goldbring asks whether every locally universal group contains an existentially closed group (Question 2.1.4), and whether a locally universal group can be finitely presented (Question 2.1.5). Higman's group in part 1 answers both: it is finitely presented and locally universal, and the paper itself quotes the theorem that no existentially closed group embeds in a finitely
presented group. This is a direct consequence of Higman's theorem. We found no place where it is written down (two web searches and arXiv:2006.14048, 2026-12-16), but it may well have been noticed.
