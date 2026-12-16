---
rg: 2
id: nilradical-kourovka-21-38
kind: claim
title: An explicit subgroup of Thompson's group F is infinite and has spread exactly one (Kourovka 21.38, answered by Nilradical)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 16 September 2026:
[record](https://nilradical.ai/results/kourovka-21-38/),
[Lean theorem `Kourovka.P21_38.notebookStatement`](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/Kourovka/Problems/P21_38/Solution.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.38.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. The Notebook (version 52, 14 December 2026) prints this answer with the note that S. Corson, who communicated the question, confirmed the solution.

## Statement

There is an infinite group `G` such that

1. for every nontrivial `x ∈ G` there is a `y ∈ G` with `⟨x, y⟩ = G`;
2. there are nontrivial `x_1, x_2 ∈ G` for which no `y` satisfies `⟨x_1, y⟩ = ⟨x_2, y⟩ = G`.

So `G` has spread exactly one. In the Lean file (`diagonal_hasSpreadExactlyOne`), but not in the final statement: `G` is the group of all elements of Thompson's group `F` whose slopes at the two ends of the interval are equal.

## The question

Kourovka Notebook 21.38, S. Harper and C. Donoven, communicated by S. Corson, 2026: does there exist a group with spread equal to 1? Finite groups never have spread one (Burness, Guralnick, Harper 2021). **Answer: yes.** The question is answered as printed, and the original question of Donoven and Harper, which asks for an infinite group, as well.

## The idea

Point 1 is a case of a theorem of Gili Golan-Polak on `F`: for a nontrivial `f` one can prescribe the slopes of a partner `g` at the two ends and then `f` and `g` generate all elements of `F` with slopes in the group spanned by those of `f` and `g`. For point 2, note that an element with equal slopes at both ends must fix an inner point: near one end it is above the diagonal and near the other below, or it is the identity near an end. Take two elements whose supports are disjoint intervals. Whatever `y` is, its fixed point is also fixed by one of the two, and then that one and `y` cannot generate `G`.

## What it means for us

- **More than asked.** The group is explicit, and the same pair defeats every `y`.
- **Our pages.** Their Lean foundations for Thompson's group are adapted from the Lean files of this repository, which they name with version and licence. None of our pages is about spread. A remark of ours that is not in their record: `G` is the kernel of the difference of the two logarithmic slopes, so by the theorem of Bieri, Geoghegan and Kochloukova on the invariants of `F` it is of type F_∞, in particular finitely presented.
- **Next question.** None that we would take up.
