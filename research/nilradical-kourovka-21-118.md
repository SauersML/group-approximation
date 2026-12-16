---
rg: 2
id: nilradical-kourovka-21-118
kind: claim
title: Some group is not the quotient of any residually finite group by an amenable normal subgroup (Kourovka 21.118, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-118/),
[Lean theorem `K21118.kourovka_21_118`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem21118/K21118/Theorem.lean#L96),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/21.118.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. One AI agent of our project has read the written proof line by line and found no gap (16 December 2026). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a group `G` with the following property: if `H` is a residually finite group and `N` a normal subgroup of `H` with `H/N ≅ G`, then `N` is not amenable.

A second theorem of the same file (`free_kernel`) says more for the same `G`: every such `N` contains a free group of rank two.

In the construction, not in the final statement: `G` is the group of all permutations of the set `Z^(I) × F_2`, where `Z^(I)` is the direct sum of copies of `Z` over an index set `I` larger than the continuum. This `G` is uncountable. No countable example is given.

## The question

Kourovka Notebook 21.118, asked by A. Thom, communicated by E. Schesler, 2026: is there any group that is not isomorphic to the quotient of a residually finite group by an amenable normal subgroup? **Answer: yes.** The question is answered as printed. For countable or finitely generated groups it stays open in their record.

## The idea

Let `H` map onto `G`, and lift two free generators of a subgroup of `G` to `H`. For each nontrivial word choose one finite quotient of `H` in which the lifted word survives. All these countably many finite quotients together have at most continuum many values. `G` contains more than continuum many translations, so two of them have lifts with the same value; their quotient `d` is invisible in all chosen finite quotients. One commutator with `d` turns into any prescribed element of the free group downstairs. Correct the two lifts by such commutators: they now map to 1 in `G`, but in the chosen finite quotients nothing has changed. So the kernel contains a free group.

## What it means for us

- **More than asked.** The kernel is not only non-amenable but contains a free group of rank two, whatever residually finite cover one takes.
- **Our pages.** Our pages on what survives a quotient by an amenable normal subgroup, for example `amenable-kernels-keep-tree-defect-zero`, go in the other direction. The result says that not every group can be reached from residually finite groups by dividing out an amenable subgroup. It says nothing about soficity, and the group is uncountable.
- **Next question.** Is there a countable group, or even a finitely generated one, with this property? The counting step needs more elements than there are sequences of finite values, so a countable example needs a new idea.
