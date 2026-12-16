---
rg: 2
id: nilradical-kourovka-21-103
kind: claim
title: A countable product of complete minimal topological groups need not be minimal (Kourovka 21.103, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-103/),
[Lean theorem `ProdMin.kourovka_21_103`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem21103/ProdMin.lean#L12),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/21.103.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a sequence of Hausdorff topological groups `G_0, G_1, …`, each of them locally compact, Raikov complete and minimal, whose product with the product topology is not minimal.

Minimal means: there is no strictly coarser Hausdorff group topology on the same group.

## The question

Kourovka Notebook 21.103, V. V. Uspenskii, communicated by D. Peng, 2026: is an arbitrary product of Raikov complete minimal groups minimal? For finite products this is known, and also for groups with trivial centre (Megrelishvili). **Answer: no**, already for countably many locally compact groups. The question is answered as printed.

## The idea

Each `G_n` is a compact group of functions to `F_2` on a discrete set, extended by a discrete group `N_n` that moves this set. A central element `s_n` of order two in `N_n` acts trivially. The groups `N_n` are made from words on a very large set of letters with a strong colouring of pairs, due to Shelah: whenever one chooses, for each point of the set, an element of `N_n` other than 1 and `s_n` that fixes this point, two of the chosen elements have commutator `s_n`. This forces every coarser topology on `G_n` to agree with the given one. In the product one can let each level act through the next one as well. This gives a Hausdorff topology in which no finite number of tests can see the first coordinate, so it is strictly coarser.

## What it means for us

- **More than asked.** Countably many factors, and all of them locally compact. By their record there is also a written construction with powers of one single group; it is not part of the Lean theorem.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
