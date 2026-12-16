---
rg: 2
id: nilradical-kourovka-8-55
kind: claim
title: Every quasivariety of groups with a nontrivial law is a product of indecomposable ones in exactly one way, in order (Kourovka 8.55, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-8-55/),
[Lean theorem `K855.kourovka_8_55`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem855/K855/Theorem.lean#L63),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/8.55.md).
Their record gives credit for earlier work to B. H. Neumann, H. Neumann and P. M. Neumann (the theorem for varieties), A. N. Fëdorov (shortest laws, partial results for quasivarieties), A. I. Budkin and A. A. Matveev (related results).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

A *quasivariety* is a class of groups defined by rules of the form "if these finitely many equations hold, then this one holds". `AB` is the class of groups with a normal subgroup in `A` and quotient in `B`.

The quasivarieties in which some nontrivial law holds are closed under this product, and each of them is the product of a unique finite sequence of indecomposable ones. (The trivial class is the empty product.) So without the trivial class they form a free semigroup.

## The question

Kourovka Notebook 8.55 (arXiv:1401.0300v52), A. Yu. Olshanskii, 1982: the quasivarieties in each of which a nontrivial identity holds form a semigroup under multiplication. Is it free? **Answer: yes,** if the trivial class is left out or counted as the unit; it cannot be part of a free semigroup.

## The idea

For varieties this is a theorem of B. H., H. and P. M. Neumann. For quasivarieties quotients are not at hand. Write a shortest law of `D` as a closed path in a group of `D`. In a wreath product this gives a copy of any `X` in `A` inside the part of the group that all maps to `D` kill. So `A` can be recovered from `AD`. A similar step recovers the last factor. Existence follows by induction on the length of a shortest law.

## What it means for us

- **More than asked:** nothing beyond the question.
- **Our pages:** sofic, LEF and many other classes on our pages are quasivarieties (for instance `kl-class-is-a-quasivariety`), but no nontrivial law holds in them, and then unique factorization fails: the class `T` of torsion-free groups has `TT = T`. So the theorem says nothing about them.
- **Next question:** none that we would take up.
