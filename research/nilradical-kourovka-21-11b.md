---
rg: 2
id: nilradical-kourovka-21-11b
kind: claim
title: The group of finitely supported permutations of an infinite set is not a homomorphic image of a nonprincipal ultraproduct over a countable index set (Kourovka 21.11(b), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-11b/),
[Lean theorem `Bergman.kourovka_21_11b`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2111b/Bergman.lean#L226),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/21.11b.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. One AI agent of our project has read the written sketch and the Lean file of the proof line by line and found no gap (16 December 2026); we have not run it. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `X` be an infinite set and `FSym(X)` the group of all permutations of `X` that move only finitely many points. Let `U` be a nonprincipal ultrafilter on a countable set `I` and `(G_i)`, `i ∈ I`, any family of groups. Then no homomorphism from the ultraproduct of the `G_i` along `U` has image `FSym(X)`.

## The question

Kourovka Notebook 21.11(b), G. M. Bergman, 2026 (Question 18 of his paper in Pacific J. Math. 274 (2015)): can the group of finitely supported permutations of an infinite set be written as a homomorphic image of a nonprincipal ultraproduct of a countable family of groups? **Answer: no**, for every infinite set. Part (b) is answered as printed. Part (a), about infinite finitely generated groups of finite exponent, is not treated.

## The idea

In an ultraproduct over a countable set one can solve infinitely many equations `y_0 = P_0(y_1)`, `y_1 = P_1(y_2)`, … at once, if every finite part can be solved: in the `i`-th factor solve only the first few of them. So the same holds in every image. In `FSym(X)` choose disjoint blocks of four points and let `P_n` be a word with transpositions of block `n` such that `P_n(x)` never commutes with one fixed transposition `c_n` of its block, and differs from `x` only on this block. If `y_0` had finite support, it would fix some block `n`, and going along the equations `y_n` would fix the two points of `c_n` and commute with it. This is impossible.

## What it means for us

- **More than asked.** `X` may have any cardinality, and only the index set has to be countable.
- **Our pages.** `finitary-symmetric-groups-are-no-ultraproduct-images` is on the same question and credits this result.
- **Next question.** Part (a): is some infinite finitely generated group of finite exponent an image of such an ultraproduct?
