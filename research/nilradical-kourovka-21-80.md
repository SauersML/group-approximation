---
rg: 2
id: nilradical-kourovka-21-80
kind: claim
title: Some finitely generated left-orderable group has exactly two conjugacy classes (Kourovka 21.80, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-80/),
[Lean theorem `K2180.answer`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem2180/K2180/Theorem.lean#L20),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/21.80.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a nontrivial finitely generated group with a total order that is invariant under multiplication from the left, in which any two nontrivial elements are conjugate.

## The question

Kourovka Notebook 21.80, Y. Lodha and A. Navas, 2026: do there exist finitely generated left-orderable groups with only one nontrivial conjugacy class? **Answer: yes.** The question is answered as printed. D. Osin had finitely generated torsion-free groups with two conjugacy classes, without an order. V. V. Bludov and A. M. W. Glass had left-orderable ones that are not finitely generated.

## The idea

Fix finitely many letters from the start and read them as increasing maps of the real line that may still change. Go through all words `w`. For each one, arrange that from now on either `w = 1` or `w = v r v^{-1}`, with a fixed letter `r` and a word `v` in the same letters. The danger is that storing the conjugator changes `w` itself. The line is labelled by a pattern that comes back again and again, also reversed, so there is always room far away from the places that `w` can reach. There one hides the conjugator in nested copies of small intervals and reads it off with a commutator. A limit over all words gives the group. It acts on the line in the limit, and this gives the order.

## What it means for us

- **More than asked.** Nothing beyond the question is in the Lean statement. The result also answers 21.79, since every element is conjugate to its square.
- **Our pages.** `osin-torsion-free-two-conjugacy-class-groups-exist` has Osin's groups. The new group is simple and left-orderable, so by `amenable-fg-simple-groups-are-not-left-orderable` it is not amenable. It has no order invariant from both sides, since every nontrivial element is conjugate to its inverse. By `conjugacy-finite-recursive-presentation-solvable-wp` a recursive presentation would give it a solvable word problem.
- **Next question.** Is there such a group that is recursively presented, or even finitely presented?
