---
rg: 2
id: nilradical-kourovka-8-45
kind: claim
title: A class of groups closed under subgroups can be intersected with every other class without losing residual properties exactly if it is a variety (Kourovka 8.45, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-8-45/),
[Lean theorem `Merzlyakov.kourovka_8_45`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem845/Merzlyakov/Word.lean#L131),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/8.45.md).
Their record gives credit for earlier work to G. Birkhoff (varieties), V. A. Gorbunov, V. I. Tumanov and M. M. Stronkowski (classes closed under subdirect products).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

`G` is *residually* `X` if every `g ≠ 1` in `G` survives in some quotient of `G` that lies in the class `X`. Say that `(X,Y)` *works* if every group that is residually `X` and residually `Y` is residually `X ∩ Y`.

1. Let `X` contain the trivial groups and be closed under isomorphisms and subgroups. Then `(X,Y)` works for every class `Y` if and only if it works for every `Y` that consists of the copies of one group, and if and only if `X` is closed under Cartesian products and quotients.
2. For any two classes: take a set `R` of words in a free group and add again and again every word that dies in all quotients of the free group in `X` in which the present words die, and the same for `Y`. The pair works if and only if, for every `R` and every alphabet, one gets in this way every letter that dies in all quotients in `X ∩ Y` in which `R` dies.

## The question

Kourovka Notebook 8.45 (arXiv:1401.0300v52), Yu. I. Merzlyakov, 1982: when does it follow that a group is residually an `(X ∩ Y)`-group, if it is residually an `X`-group and residually a `Y`-group? **Answer: point 2 for a pair, point 1 for one class against all others.** Point 2 is close to a restatement; point 1 is the real theorem.

## The idea

By Birkhoff's theorem the classes in point 1 are the varieties, and for a variety everything is easy: a residually `X` group is in `X`. For the converse take `H` in `X` and a quotient `K` of `H`. The square `H × H` maps onto `H × K` in two ways whose kernels meet in 1, so it is residually a copy of `H × K`, and it is residually `X`. If the pair works, `H × K` is in `X`, and so is `K`.

## What it means for us

- **More than asked:** point 1: it is enough to test classes that consist of a single group.
- **Our pages:** a warning for pages that combine two residual properties: finite groups, finite `p`-groups and soluble groups do not form varieties, so none of these classes works with every partner. The simplest example is in their sketch: the integers are residually finite 2-groups and residually finite 3-groups, but only the trivial group is both. See also `residually-p-for-some-prime-is-sigma4-complete`.
- **Next question:** none that we would take up.
