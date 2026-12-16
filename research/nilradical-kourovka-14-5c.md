---
rg: 2
id: nilradical-kourovka-14-5c
kind: claim
title: Some countable group has group topologies t0 < t1 < t2 between which no further group topology fits in either step, and yet an infinite chain of group topologies between t0 and t2 (Kourovka 14.5(c), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-14-5c/),
[Lean theorem `Arnautov.kourovka_14_5c`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem145c/Arnautov/Notebook.lean#L32),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/14.5c.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof. The result answers only part (c) of the problem; part (a) is not treated.

## Statement

There is a countable infinite group `G` with Hausdorff group topologies `τ_0`, `τ_1`, `τ_2`, each strictly finer than the one before, such that

1. no group topology lies strictly between `τ_0` and `τ_1`, and none strictly between `τ_1` and `τ_2`;
2. there is an infinite sequence of Hausdorff group topologies, each strictly finer than the one before, all of them strictly between `τ_0` and `τ_2`.

## The question

Kourovka Notebook 14.5(c), V. I. Arnautov, 1999: is there a countable group with a finite chain of Hausdorff group topologies that cannot be refined, and an infinite chain of group topologies strictly between its two ends? **Answer: yes.** Part (c) is answered as printed. The Notebook prints answers to (b), by Arnautov (2010), and to (d), by D. Peng ([arXiv:2310.08269](https://arxiv.org/abs/2310.08269)).

**Earlier work, by their record.** V. I. Arnautov proved that no nilpotent group is an example, and later built an infinite chain after changing the two ends. D. Peng has two chains with common ends, but both are infinite. M. Megrelishvili is named for related arguments with stabilizers.

## The idea

`G` consists of the invertible affine maps that move only finitely many coordinates of the rational sequences with finite support. Let `f` be the sum of the coordinates. A small element for `τ_0` is one that acts only on coordinates far out. For `τ_1` it must also fix the origin, and for `τ_2` it must also preserve `f`. In both steps the smaller subgroup `Q` has only two double cosets in the larger one: `P = Q ∪ QgQ` for every `g` outside `Q`. So a group topology in between either has `Q` as a neighbourhood of 1 or contains, in every neighbourhood, a whole `P`; it is one of the two ends. For the infinite chain one allows translations and asks only that `f` changes by a multiple of `2^k`, for `k = 0, 1, 2, …`.

## What it means for us

- **More than asked:** the finite chain has two steps, which is the least possible, and the infinite chain is an increasing sequence.
- **Our pages:** none, the subject is outside ours.
- **Next question:** none that we would take up.
