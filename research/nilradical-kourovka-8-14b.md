---
rg: 2
id: nilradical-kourovka-8-14b
kind: claim
title: An existentially closed torsion-free locally nilpotent group need not be characteristically simple (Kourovka 8.14(b) for this one of its four classes, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-8-14b/),
[Lean theorem `K814.kourovka_8_14b`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem814b/K814.lean#L20),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/8.14b.md).
Their record gives credit for earlier work to B. J. Maier (amalgams of torsion-free nilpotent groups), F. Leinen (existentially closed groups in such classes), S. Thomas (counterexamples in related locally finite classes).

**Status.** This answers only part of the problem, the first of the four classes in part (b). The other three classes (locally soluble groups) stay open. Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `LN+` be the class of torsion-free groups in which every finitely generated subgroup is nilpotent. `G` in `LN+` is *existentially closed* if every finite system of equations and inequations with constants from `G` that has a solution in some larger group in `LN+` has a solution in `G`.

There is an existentially closed `G` in `LN+` with a subgroup `N`, `1 ≠ N ≠ G`, that every automorphism of `G` maps to itself.

**In the written sketch only:** the group is uncountable. The proof needs this, because it tells elements apart by counting levels (see the idea).

## The question

Kourovka Notebook 8.14(b), first of four classes (arXiv:1401.0300v52), O. H. Kegel, 1982: let `G` be existentially closed in the class of all torsion-free locally nilpotent groups, of all locally soluble `π`-groups, of all torsion-free locally soluble groups, or of all locally soluble groups. Is `G` characteristically simple? **Answer: no for the first class.** The other three classes are not touched. Part (a), on locally finite `p`-groups, was answered (not always) by S. Thomas in 1985.

## The idea

In such a group `x` lies below `y` if a power of `x` is in the normal closure of `y`. This gives a dense order of levels. In a countable group one can shift levels at will. So build an uncountable group by steps that add, uncountably often, new levels above one element `a` but none above another element `b` that lies higher. The elements with uncountably many levels above them form a subgroup that contains `a` but not `b`. Every automorphism keeps the order of the levels, so it keeps this subgroup.

## What it means for us

- **More than asked:** no.
- **Our pages:** our pages on existentially closed groups (`existentially-closed-groups-contain-every-finite-table`, `local-approximation-properties-are-decided-by-ec-groups`) are about the class of all groups. There such groups are simple (B. H. Neumann), so nothing like this can happen.
- **Next question:** the three locally soluble classes. We would not take it up.
