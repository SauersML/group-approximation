---
rg: 2
id: nilradical-kourovka-10-55
kind: claim
title: An abelian p-group is slender over its endomorphism ring iff its socle has no complete chain and two matrix tests hold (Kourovka 10.55, a criterion by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-10-55/),
[Lean theorem `Mader.kourovka_10_55`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1055/Mader/Notebook.lean#L12),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/10.55.md).
Their record credits A. Mader for the question and the totally projective case, S. V. Rychkov for passing it on, M. Huber, K. Eda and P. Keef for earlier results, and R. Dimitrić, R. El Bashir and T. Kepka for general criteria for slender modules.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `A` be an abelian `p`-group and `E` its endomorphism ring. `A` is *slender* over `E` if every `E`-linear map from the countable power `E^N` to `A` is zero on all sequences that begin with enough zeros. Let `A[p] = {a : pa = 0}`. Then `A` is slender over `E` if and only if

1. there is no descending sequence `B_0 ⊇ B_1 ⊇ …` of non-zero fully invariant subgroups of `A[p]` with intersection 0 that is complete, that is, such that for all `b_n ∈ B_n` there are `z_n ∈ B_n` with `z_n = b_n + z_{n+1}` for all `n`;
2. there are a matrix `T` over `E` with finite rows, a column index `d`, and columns `s_0, s_1, …` over `E` such that `Ty = 0` has only the solution `y = 0` with entries in `A[p]`, each `s_n` has at the place `d` an entry that acts as the identity on `A[p]`, and each row of `Ts_n` acts as 0 on `A[p]` for all large `n`;
3. the same with two changes: the entries of `y` are taken from the part of `A[p]` that is killed by all endomorphisms with image in `pA`, and "acts as" refers to `A/pA`.

## The question

Kourovka Notebook 10.55, A. Mader, communicated by S. V. Rychkov, 1986: *which* abelian `p`-groups are slender over their endomorphism rings? The answer is a criterion. Whether it counts as the description that was asked for is a matter of taste: the matrices may be infinite, and one has to find them or to exclude them.

## The idea

A map that is not zero on any tail can be moved into the socle `A[p]`. There two things can go wrong: the images of the tails shrink to 0 in a complete way (point 1), or they have a common non-zero element. In the second case the map can be changed so that it kills all finite sequences but not the constant sequence 1, and it is seen either on `A[p]` or on `A/pA`. The matrices are what excludes such a map.

## What it means for us

- **More than asked:** nothing.
- **Our pages:** none is touched.
- **Next question:** none that we would follow.
