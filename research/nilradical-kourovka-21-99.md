---
rg: 2
id: nilradical-kourovka-21-99
kind: claim
title: In some finite transitive permutation group every element that takes one given point to another has exactly one fixed point (Müller's conjecture, Kourovka 21.99, refuted by Nilradical and by Muliarchyk)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 9 September 2026:
no record page (see Status),
[Lean theorem `Kourovka.P21_99.not_notebookStatement`](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problems/P21_99/Solution.lean),
[problem page with an outline of the proof](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problems/P21_99/README.md).

**Status.** Lean proof recorded in their repository, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. They do not count this among their own discoveries: Kyrylo Muliarchyk also has a [complete counterexample](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka_21.99_solution.pdf), and they say that the priority is not settled. The Notebook (version 52, 14 December 2026) credits Muliarchyk alone. We have not read that solution.

## Statement

There are a finite set `Ω`, a transitive group `G` of permutations of `Ω` and two different points `α`, `β` such that every `g ∈ G` with `α^g = β` has exactly one fixed point.

In the construction, not in the final statement: `Ω` has `6·5^14 = 36 621 093 750` points, in six blocks of size `5^14`.

## The question

Kourovka Notebook 21.99, P. Müller, 2026, stated as a conjecture: if `G` is transitive on a finite set, then for any two different points some element takes the first to the second and has a number of fixed points different from 1. **Answer: the conjecture is false.** It is refuted as printed.

## The idea

A finite linear group, given by a list of 384 transformations, acts on a space of dimension 18 over the field with five elements and permutes six quotients of dimension 14. The points are the elements of these six quotients, and the translations act too. An element that takes the first chosen point to the second moves block 0 to block 2 and fixes exactly two blocks. In one of them the equation for a fixed point always has exactly one solution. In the other a linear functional shows that it has none, whatever the translation is, because of the choice of the second point. The other blocks are moved and contain no fixed point. The list was found by a computer search, and Lean checks it.

## What it means for us

- **More than asked.** Nothing.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
