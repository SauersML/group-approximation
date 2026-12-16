---
rg: 2
id: nilradical-kourovka-21-17
kind: claim
title: A section of a finite power of a metabelian group need not embed in a quotient of a product of subgroups of that group (Kourovka 21.17, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-17/),
[Lean theorem `Bergman.kourovka_21_17`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2117/Bergman/Notebook.lean#L18),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/21.17.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There are a metabelian group `G` and a group `T` such that

1. `T` is a quotient of a subgroup of a finite power of `G`;
2. if `(S_i)`, `i ∈ I`, is any family of subgroups of `G`, finite or infinite, with repetitions allowed, then `T` does not embed in any quotient of the full product of the `S_i`.

In the construction, not in the final statement: `G` has order 625, and five copies of `G` are enough in point 1.

## The question

Kourovka Notebook 21.17, G. M. Bergman, 2026 (Question 27 of his paper in Algebra Universalis 26 (1989)): write H, S, P, P_f for the passage to quotients, subgroups, products and finite products. Is `H(S(P_f(M)))` contained in `S(H(P(S(M))))` for every class `M` of metabelian groups? **Answer: no**, already for a class with one group. The question is answered as printed.

## The idea

Look for a rule of the form "if these equations hold, then that one holds" which is true in every quotient of a product of subgroups of `G`, but not in `T`. In `G` a double commutator reads off a determinant. This makes it possible to write the conclusion of the rule as a product of commutators in which the premises appear, with exponents that may differ from coordinate to coordinate. So if the premises become trivial in a quotient, the conclusion does too. In five copies of `G`, indexed by the elements of the field with five elements, choose a normal subgroup of functions made of `t²` and `t³`. Modulo it the premises hold, but the conclusion is the linear function `4t`, which is not of this form.

## What it means for us

- **More than asked.** One finite group is enough.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
