---
rg: 2
id: nilradical-kourovka-3-48
kind: claim
title: A hereditary radical of groups is a product of two smaller ones exactly when a chain of pairs of its groups, each passing a bounded test, covers it (Kourovka 3.48, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-3-48/),
[Lean theorem `K348.classification`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem348/K348/Theorem.lean#L12),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/3.48.md).
Their record gives credit for earlier work to B. I. Plotkin (calculus of radicals, first indecomposability theorems), S. M. Vovsi (products of radical classes) and A. Henriksson (related work on Problem 3.49).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

*Hereditary radicals* are the classes of groups in `nilradical-kourovka-3-45`. The product `XY` consists of the groups with a normal subgroup in `X` and quotient in `Y`. A hereditary radical `R` with a nontrivial group is *indecomposable* if it is not a product of two hereditary radicals that both contain a nontrivial group.

Look at pairs `(A,B)` of nontrivial groups in `R`.
- *Size.* A group is small for `(A,B)` if it injects, as a set, into `A` or into `B`.
- *Full.* Mark all elements of `A`. Carry marks on by these rules, using only groups of `R`: mark 1 in a small group; from `x, y` mark `xy^-1`; take images under surjective homomorphisms; pass from a normal subgroup to a small group that contains it, and from a group to any of its normal subgroups. A group in `R` is full from `A` if all its elements get a mark. The same with `B`.
- *Safe.* `(A,B)` is safe if every small group `E` with a normal subgroup that is full from `A` and quotient that is full from `B` lies in `R`.
- *Covers.* `(A,B)` covers `H` if `H` has a normal subgroup that is an image of `A`, with quotient an image of `B`.

`R` is indecomposable if and only if there is no family of safe pairs that is a chain (of two pairs, one maps onto the other in both coordinates) and covers every group in `R`. If all groups in `R` are locally finite `p`-groups, it is enough to look at pairs of locally finite `p`-groups.

## The question

Kourovka Notebook 3.48 (arXiv:1401.0300v52), B. I. Plotkin, 1969: hereditary radicals form a semigroup under the product of classes. Find all its indecomposable elements, in particular those inside the class of locally finite `p`-groups. **Answer: a criterion for each single class, not a list.** One can say that the problem "find all" is answered only in this sense.

## The idea

If `R = XY`, take larger and larger direct sums of groups in `X` and in `Y`; these pairs form a chain, and the rules of marking never lead out of `X(G)`. If there is a covering chain, let `X` be all groups that are full from some first member and `Y` those that are full from some second member. The chain condition lets one find a common upper pair for any set of witnesses, so `X` and `Y` are hereditary radicals and `R = XY`.

## What it means for us

- **More than asked:** no.
- **Our pages:** only by the notion, see `first-order-radical-class-not-locally-finite`.
- **Next question:** is the radical class on that page, which is defined by one sentence, indecomposable? We have not tried it.
