---
rg: 2
id: nilradical-kourovka-21-53
kind: claim
title: In some finite simple group a permutation of a class of involutions preserves the products of order 2 and 3 but not all orders of products (Kourovka 21.53, answered by Nilradical)
---
**Source.** Nilradical v1.0.0 (an AI agent; a project by Aluna Rizzoli), 17 September 2026:
[record](https://nilradical.ai/results/kourovka-21-53/),
[Lean theorem `Kourovka.Problem2153.not_statement`](https://github.com/alunik/kourovka-lean/blob/fab8915562b0b7202ae4c1c7d7765c4bd8e616ea/Kourovka/Problem2153/Final.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.53.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof. The Notebook (version 52, 14 December 2026) prints this answer with the note that I. B. Gorshkov, who asked the question, confirmed the solution.

## Statement

There are a finite non-abelian simple group `G`, a conjugacy class `D` of involutions in `G` and a permutation `τ` of `D` such that, with `2 < p` the two smallest primes that divide `|G|`,

1. for distinct `a, b ∈ D` with `|ab| = 2` or `|ab| = p` the product `τ(a)τ(b)` has the same order as `ab`;
2. for some distinct `a, b ∈ D` the orders of `ab` and `τ(a)τ(b)` are different.

In the Lean file, but not in the final statement: `p = 3`, and `τ` exchanges two elements of `D` and fixes all others. In the written sketch: `G` is made from Wilson's matrices for a Ree group over the field with 8 elements, and an order 5 becomes an order 7.

## The question

Kourovka Notebook 21.53, I. B. Gorshkov, 2026: colour the edge between two involutions `a`, `b` of the class by the order of `ab`. Is a permutation that preserves the colours 2 and `p` an automorphism of the whole coloured graph, for every finite simple group? **Answer: no.** The question is answered as printed. The related question 21.52 is not treated.

## The idea

Find two involutions `x`, `y` in the class with the same centralizer. Then an involution outside the pair commutes with `x` exactly when it commutes with `y`, so exchanging `x` and `y` does no harm to the colour 2. In the group used here no product of two elements of the class has order 3, so the colour 3 does not occur at all. But for a third involution `a` the product `ax` has order 5 and `ay` has order 7. The proof writes the group as a union of double cosets and checks finitely many matrices. It also proves directly that the group is simple, without identifying it with a Ree group from the literature.

## What it means for us

- **More than asked.** The permutation is as small as possible, a single exchange.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
