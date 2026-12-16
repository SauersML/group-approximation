---
rg: 2
id: nilradical-kourovka-11-89
kind: claim
title: An abelian group is an image of the power Z^I iff it is small enough and carries an additive map on bounded functions that solves factorial equations (Kourovka 11.89, a criterion by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-11-89/),
[Lean theorem `Rychkov.kourovka_11_89`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1189/Rychkov/Notebook.lean#L90),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/11.89.md).
Their record credits S. V. Rychkov for the question, R. J. Nunke for the countable case and the factorial recurrences, B. Goldsmith, T. Kelly and S. L. Wallutis for cotorsion images, and M. Dugas, R. Göbel, M. Huber, B. Wald and S. Shelah for related results.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `I` be an infinite set of cardinality `κ`, `A` an abelian group, and `B` the group of all functions `I → Z` with finitely many values. Call a sequence `u_0, u_1, …` in `B` *admissible* if for each `i ∈ I` only finitely many `u_n(i)` are different from 0. Then `A` is an image of `Z^I` if and only if `|A| ≤ 2^κ` and there is a homomorphism `m: B → A` such that

1. for every admissible sequence there are `y_n ∈ A` with `y_n = m(u_n) + (n + 2)y_{n+1}` for all `n ≥ 0`;
2. every element of `A` occurs as `y_0` for some admissible sequence and some solution.

A homomorphism `m: B → A` is the same as a finitely additive function on the subsets of `I` with values in `A`.

## The question

Kourovka Notebook 11.89, S. V. Rychkov, 1990: *describe* the epimorphic images of `Z^k` for an infinite cardinal `k`; for countable `k` this is due to Nunke (1963). The answer is a criterion for all infinite `k`. Whether it counts as the description that was asked for is a matter of taste: it replaces a map on unbounded functions by a map `m` on bounded ones, and one still has to find `m`. It does not list the groups, and Nunke's description is not recovered as a special case in the sketch.

## The idea

Every integer has a factorial expansion with bounded digits. So every function `x_0: I → Z` can be written by `x_n = u_n + (n + 2)x_{n+1}` with bounded functions `u_n`. A map `Z^I → A` restricted to `B` gives `m`, and the equations hold with `y_n` the image of `x_n`. Conversely, given `m`, the equations define the image of `x_0` up to a divisible subgroup of `A`. Such a subgroup splits off, and a divisible group of size at most `2^κ` is itself an image of `Z^I`.

## What it means for us

- **More than asked:** nothing.
- **Our pages:** none is touched.
- **Next question:** none that we would follow.
