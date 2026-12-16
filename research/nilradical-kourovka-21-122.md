---
rg: 2
id: nilradical-kourovka-21-122
kind: claim
title: In some profinite group the fourth powers form a countably infinite set (Kourovka 21.122, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-21-122/),
[Lean theorem `K21122.kourovka_21_122`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem21122/K21122/Theorem.lean#L135),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/21.122.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a profinite group `G` such that the set `{x^4 : x ∈ G}` is infinite and countable.

In the construction, not in the final statement: `G` is a closed subgroup of a product of finite 2-groups `E_0, E_1, …`, and its fourth powers are 1 and one element for each `n`, supported on the factor `E_n` alone.

## The question

Kourovka Notebook 21.122, P. Shumyatsky, 2026: let `w` be a group word and `G` a profinite group; is the set of values of `w` in `G` either finite or at least of the size of the continuum? **Answer: no**, already for `w = x^4`. The question is answered as printed. The sketch says that this refutes the strong conciseness conjecture of Detomi, Klopsch and Shumyatsky for profinite groups, because the values topologically generate an infinite subgroup.

## The idea

Each `E_n` has one nontrivial fourth power, and an element `x_n` of `E_n` carries a list of `n` bits and one further bit. The fourth power is nontrivial only if all `n` bits of the list are 0 and the further bit is 1. In the product, admit only those sequences in which the list of `x_n` consists of the further bits of `x_0, …, x_{n−1}`. This is a closed subgroup. The fourth power of an element then lives at the place of its first 1 and nowhere else. So there is one value for each place, and the value 1 if there is no such place.

## What it means for us

- **More than asked.** An explicit pro-2 group and the exact list of the values.
- **Our pages.** None on words in profinite groups.
- **Next question.** For which other powers `x^n` does this happen, for instance for odd `n`?
