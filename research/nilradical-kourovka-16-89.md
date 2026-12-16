---
rg: 2
id: nilradical-kourovka-16-89
kind: claim
title: The automorphism group of a free group of any infinite rank has finite width with respect to every generating set (Bergman's question, Kourovka 16.89, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-16-89/),
[Lean theorem `Bergman.kourovka_16_89`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1689/Bergman.lean#L70),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/16.89.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, a check by the Lean kernel, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `F` be a free group of infinite rank, countable or not.

1. If `S` generates `Aut(F)`, there is a number `N` such that every automorphism of `F` is a product of at most `N` elements of `S` and their inverses.
2. Every function `L` from `Aut(F)` to the natural numbers with `L(g^{-1}) = L(g)` and `L(gh) ≤ L(g) + L(h)` is bounded.

## The question

Kourovka Notebook 16.89, G. M. Bergman, communicated by V. Tolstykh, 2006: does the automorphism group of an infinitely generated free group have finite width? **Answer: yes**, for every infinite rank. The question is answered as printed; the bound may depend on the generating set.

**Earlier work, by their record.** V. Tolstykh proved it for countable rank ([arXiv:math/0406586](https://arxiv.org/abs/math/0406586), Corollary 4.4), and the corresponding statement for free nilpotent groups of any infinite rank. The other names stand for tools. G. M. Bergman's theorem on infinite symmetric groups is used in the proof, and so is the compression of automorphisms, in the spirit of R. M. Bryant and V. A. Roman'kov ([doi](https://doi.org/10.1006/jabr.1998.7559)). A. Henriksson's preprint on Problem 16.92 ([doi](https://doi.org/10.5281/zenodo.24877799)) writes automorphisms in uncountable rank as two commutators with shifts; it does not give the bound for the width, because its conjugators may vary.

## The idea

Point 1 is point 2 for the word length. Suppose `L` is not bounded. By Bergman's theorem on infinite symmetric groups `L` is bounded on the permutations of a basis. Every automorphism is a product of two that each fix as many basis elements as there are; so there is a sequence `f_n` of such automorphisms with `L(f_n) > n`. Conjugate them by permutations into a good position with respect to one array of letters, whose columns are indexed by a free group on `t_1, t_2, …`. Then there is **one** automorphism `D` such that every `f_n` is, up to these permutations, the commutator of `D` with the shift by `t_n`. Shifts are permutations as well, so `L(f_n)` is at most `2L(D)` plus a constant, a contradiction. The new point is that `D` does not depend on `n`.

## What it means for us

- **More than asked:** point 2. We add a consequence: if `Aut(F)`, as an abstract group, acts by isometries on a metric space, then all orbits are bounded. Apply point 2 to the distance from a point `x` to `gx`, rounded up. For such a group this contains the fixed point property on Hilbert spaces and on trees.
- **Our pages:** none on automorphism groups of free groups of infinite rank.
- **Next question:** none that we would take up.
