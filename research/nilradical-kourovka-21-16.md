---
rg: 2
id: nilradical-kourovka-21-16
kind: claim
title: A group can have finite width for every group generating set and infinite width for some monoid generating set (Kourovka 21.16, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-16/),
[Lean theorem `Width.kourovka_21_16`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2116/Width.lean#L14),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/21.16.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a group `G` such that

1. for every set `S` that generates `G` as a group there is an `n` such that every element is a product of at most `n` elements of `S ∪ S^{-1}`;
2. some set `S` generates `G` as a monoid, but for every `n` some element is not a product of at most `n` elements of `S`.

## The question

Kourovka Notebook 21.16, G. M. Bergman, 2026 (Question 9 of his paper in Bull. London Math. Soc. 38 (2006)): do there exist groups that have finite width as groups, but not as monoids? **Answer: yes.** The question is answered as printed.

## The idea

The points are sequences of permutations that are trivial from some place on, and `G` consists of all bijections that preserve, for any two points, the last place where they differ and the quotient there. For point 1: any generating set contains an element that moves the trivial sequence very far out, and then every `g` is a product of this element, its inverse and two elements of the stabilizer; the stabilizer has bounded width by an argument in the style of Bergman's theorem for symmetric groups. For point 2: let `t_n` rotate the `n`-th place with order `n + 2`. Its inverse is easy with inverses, but without them it costs `n + 1` steps, and higher places do not help.

## What it means for us

- **More than asked.** The same group has both properties, and the monoid generating set is explicit in the sketch.
- **Our pages.** None on this question.
- **Next question.** Is there a simple group with both properties? A countable example is impossible: by `nilradical-kourovka-18-83` every countable infinite group has a generating set of infinite width.
