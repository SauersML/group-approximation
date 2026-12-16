---
rg: 2
id: nilradical-kourovka-13-49
kind: claim
title: A Hausdorff group with infinitely many free ultrafilters converging to 1 is a union of two disjoint dense subsets (Kourovka 13.49, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-13-49/),
[Lean theorem `Kourovka1349.kourovka_13_49`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1349/Kourovka1349/Theorem.lean#L11),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/13.49.md).
Their record credits V. I. Malykhin for the question, I. V. Protasov for passing it on, and Y. Zelenyuk for earlier examples and the countable case of one reduction.

**Status.** Lean proof recorded by them, not run by us; it includes their proof of Kourovka 17.51. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be a Hausdorff topological group such that infinitely many free ultrafilters on `G` converge to 1. Then there is a set `S ⊂ G` such that `S` and its complement are both dense.

In the written sketch only: the same without the Hausdorff condition.

## The question

Kourovka Notebook 13.49, V. I. Malykhin, communicated by I. V. Protasov, 1995. **Answer: yes**, as printed. The word "infinitely" is needed: under the continuum hypothesis there are groups with any given finite number `n ≥ 1` of such ultrafilters and no such set (Zelenyuk, as their sketch reports).

## The idea

- By their answer to 17.51 the group has infinitely many disjoint dense sets, unless it has a countable open subgroup of exponent 2. So one may assume that the group is a union of finite subgroups `H_0 ⊂ H_1 ⊂ …`.
- Colour in stages. If infinitely many ultrafilters converge to 1, there are infinitely many ways in which a function with values 0, 1 can behave near 1. So at each stage one can choose a function `f` that behaves differently from the finitely many functions met so far.
- At stage `n` add a copy of `f` near each new point of `H_{n+1}`. Then new and old points get different colours arbitrarily close to them. Comparisons between two old points do not change, because the added function is invariant under `H_n`.

## What it means for us

- **More than asked:** nothing beyond the question.
- **A neighbour falls.** Problem 13.48 (Comfort and van Mill, communicated by Protasov) asks whether every non-discrete group in which any two dense sets meet has an infinite subgroup of exponent 2. By 17.51 as used here it has even a countable open one, if it is Hausdorff. This is our remark; the edition of the Notebook that we read (arXiv:1401.0300v52) lists 13.48 as open. It was known for abelian groups (Comfort and van Mill) and for countable groups.
- **Our pages:** none is touched.
- **Next question:** none that we would follow.
