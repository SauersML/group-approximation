---
rg: 2
id: nilradical-kourovka-13-41
kind: claim
title: No algorithm decides which first-order sentences hold in all groups that act freely on Λ-trees (Kourovka 13.41, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-13-41/),
[Lean theorem `K1341.kourovka1341`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem1341/K1341/Theorem.lean#L38),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/13.41.md).
Their record credits A. G. Myasnikov, V. N. Remeslennikov and O. Kharlampovich for the question and A. Nies for coding integers with a cyclic centralizer.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

A group is *tree-free* if it acts freely, by isometries and without inversions, on a Λ-tree for some linearly ordered abelian group Λ; the tree and Λ may depend on the group. The set of all sentences in the first-order language of groups that are true in every tree-free group is not decidable.

In the written sketch only: there is one countable tree-free group `H` such that every class of groups that contains `H` has an undecidable common theory.

## The question

Kourovka Notebook 13.41, A. G. Myasnikov and V. N. Remeslennikov, 1995: is the elementary theory of the class of all groups acting freely on Λ-trees decidable? **Answer: no.** The question is answered as printed. The class is not restricted to finitely generated groups, and the group `H` is not finitely generated.

## The idea

- For each program one writes a sentence. If the program stops, the sentence is true in every group. If not, it is false in one tree-free group.
- That group must contain arithmetic. It is a subgroup of an ultrapower of a free group, so it acts freely on an ultrapower of a tree.
- Integers are the powers of an element `a` whose centralizer is cyclic. A set of integers is stored in squares: a word `w_m = b a^m c a^{-m}` is marked if some `t` commutes with it and neither `t` nor `w_m t` is a square.
- In a free group no word is marked, because one of two consecutive powers is a square. In the ultrapower one can allow the "nonstandard" power `w_m^{2k}` (at coordinate `k`) for the integers `m` in the set and forbid it for the others. This is done with exponent sums and with a small action on `Z²`.
- With a few such sets one stores addition, multiplication and the evaluation of programs.

## What it means for us

- **More than asked:** undecidable for every class that contains `H`. Since `H` lies in an ultrapower of a free group, all its finitely generated subgroups are limit groups. So the common theory of all groups with this property is undecidable as well (our remark).
- **Our pages:** none is touched. The free groups themselves have a decidable theory (Kharlampovich and Myasnikov), so the loss happens when passing to infinitely generated groups that are locally like free ones.
- **Next question:** the common theory of all *finitely generated* tree-free groups, or of all limit groups. The proof says nothing about it. Two neighbours still stand open in the edition of the Notebook that we read (arXiv:1401.0300v52): 12.9, whether every finitely generated tree-free group has the maximal condition for abelian subgroups, and 14.18, whether every such group is discriminated by torsion-free hyperbolic groups.
