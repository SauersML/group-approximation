---
rg: 2
id: nilradical-kourovka-21-3
kind: claim
title: For all large n any two soluble subgroups of S_n or of A_n have conjugates that intersect trivially (Kourovka 21.3, first question, answered by Nilradical)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 16 September 2026:
[record](https://nilradical.ai/results/kourovka-21-3/),
[Lean theorem `Kourovka.P21_03.firstQuestion`](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/Kourovka/Problems/P21_03/Solution.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.3.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. The Notebook (version 52, 14 December 2026) prints the answer yes to this part and credits it to a preprint of A. Rizzoli; the record credits the AI agent.

## Statement

There is a number `N` such that for all `n ≥ N` and `G = S_n` or `G = A_n`: if `H` and `K` are soluble subgroups of `G`, then `H ∩ x^{-1}Kx = 1` for some `x ∈ G`.

In the written sketch only: in `S_n` the smallest possible share of such `x`, over all pairs `H`, `K`, tends to `e^{-9/2}`. No value of `N` is given.

## The question

Kourovka Notebook 21.3, M. Anagnostopoulou-Merkouri and T. C. Burness, 2026: (first question) is this true for all sufficiently large `n`? (second question) is it true for all `n ≥ 21`? **Answer: yes to the first question.** The second one is not answered here. For `S_20` the statement is false.

## The idea

A soluble permutation group contains transpositions only inside blocks of at most four points. Choose `x` at random. The two block systems are disturbed only by pairs of points that lie in a common block of both; the number of such pairs behaves like a Poisson variable with mean at most 9/2, so with probability about `e^{-9/2}` or more there is none. All other elements of a soluble group are few in a strong sense: the number of elements that move exactly `s` points is so small that with probability tending to 1 no other element is shared. For `A_n`, an odd element of a maximal soluble overgroup changes the parity of `x`, and if there is none, almost every `x` works.

## What it means for us

- **More than asked.** The sharp limit of the probability, in the sketch.
- **Our pages.** None on intersections of soluble subgroups.
- **Next question.** None that we would take up. A preprint of Qiyue Tang (hexagonmath.org/2611.00042v1, 3 November 2026) announces an answer to the second question; we have not read it.
