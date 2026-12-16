---
rg: 2
id: nilradical-kourovka-7-25c
kind: claim
title: No algorithm decides whether a group word can be expressed by given group words on every group; one fixed finite list of words is already undecidable (Kourovka 7.25(c), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-7-25c/),
[Lean theorem `K725.kourovka_7_25_c`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem725c/K725/Theorem.lean#L15),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/7.25c.md).
Their record gives credit for earlier work to A. V. Kuznetsov (reformulation with free groups), P. S. Novikov, W. W. Boone and V. V. Borisov (undecidable word problem), Q. Ren and the contributors of Small-Groups (its Lean proof).

**Status.** This answers only part of the problem, part (c). Parts (a), (b) and (d) stay open. Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `B_1, ..., B_n` be group words, read as operations. A word `A` is *expressible* by them on a group `G` if one gets the function `A` on `G` from the variables by applying the operations `B_i` finitely often, where at each step a word may be replaced by another one that gives the same function on `G`.

1. No algorithm decides from `A` and `B_1, ..., B_n` whether `A` is expressible by them on every group.
2. This is already so for one fixed finite list of words in at most four variables and for words `A` in three variables.

## The question

Kourovka Notebook 7.25(c) (arXiv:1401.0300v52), A. V. Kuznetsov, 1980: four parts: is there an algorithm that decides (a) whether a word is a Schaeffer word on every group, (b) whether a list of words is functionally complete on every group, (c) whether `A` is expressible by `B_1, ..., B_n` on every group, (d) the same for every finite group? **Answer to (c): no.** Parts (a), (b) and (d) are not touched.

## The idea

Take a finitely presented group `H` with undecidable word problem. Encode its generators by words `U_i(x,y,z)`. For each encoded relator `r`, and for `x^2`, allow the operations `(v,x,y,z) ↦ r^±1 v`. If `w = 1` in `H`, the encoded word `w` times `x` can be built up: the squares supply all conjugates of the relators. If `w ≠ 1`, there are three involutions of a set such that the `U_i` give a faithful copy of `H` when read in the right order, and give 1 for every other choice of three of them. Then every operation maps these three involutions to themselves, but the encoded `w` times `x` leaves them.

## What it means for us

- **More than asked:** point 2.
- **Our pages:** only the method: a word problem hidden in a question that does not mention groups with relations. Compare `hidden-elements-and-laws-of-sofic-groups`.
- **Next question:** part (d), for all finite groups. By Slobodskoi (1981) there are finitely presented groups in which no program separates the words that are 1 from the words that survive in a finite quotient. If the three involutions can be chosen in a finite group whenever `w` survives in a finite quotient, the answer to (d) is no as well.
