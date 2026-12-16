---
rg: 2
id: nilradical-kourovka-9-39
kind: claim
title: Every cardinal from aleph_0 to the continuum is the number of orbits of some permutation group of a countable set on all subsets, in ZFC (Kourovka 9.39, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-9-39/),
[Lean theorem `Neumann.kourovka_9_39`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem939/Neumann.lean#L26),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/9.39.md).
Their record credits P. M. Neumann for the question, H. Läuchli and P. M. Neumann for the first uncountable case, S. Shelah and S. Thomas for the solution under Martin's axiom and the use of ideals, and A. Kwela and J. Tryba for the homogeneity of ideals.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `Ω` be a countably infinite set and `m` a cardinal with `ℵ_0 ≤ m ≤ 2^{ℵ_0}`. Then some group of permutations of `Ω` has exactly `m` orbits on the set of all subsets of `Ω`.

## The question

Kourovka Notebook 9.39, P. M. Neumann, 1984. Shelah and Thomas (1988) proved it with Martin's axiom, and the Notebook said in 2001 that it was open in ZFC. **Answer: yes in ZFC**, for every infinite countable `Ω`. The question is answered as printed.

## The idea

- Make a chain of `m` ideals of subsets of `Ω`, each larger than the one before, and let `G` be the group of permutations that respect all of them. For a set `A` write down the first ideal that contains `A`, and the first one that contains the complement. There are only `m` such records.
- The task is to have so many permutations in `G` that sets with the same record lie in one orbit. On one row, a copy of the natural numbers, there is a finite chain of ideals with a matching property: "small" sets are defined step by step as those with only finitely many large sections.
- Put countably many rows together. An ultrafilter on the rows says at which level each of the `m` ideals is read off in each row. For two sets with equal records one permutation can be chosen row by row that works for all `m` ideals at once.

## What it means for us

- **More than asked:** nothing beyond the question.
- **Our pages:** none is touched.
- **Worth learning:** one ultrafilter on a countable set of rows can hold a well-ordered chain of length up to the continuum, and a matching with a finite bound in each row is enough for all members of the chain.
- **Next question:** none that we would follow.
