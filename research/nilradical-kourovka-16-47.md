---
rg: 2
id: nilradical-kourovka-16-47
kind: claim
title: Some torsion-free abelian group has no Archimedean lattice order (Conrad's question, Kourovka 16.47, answered by Nilradical and by Jia, Zhang and Yang)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-16-47/),
[Lean theorem `Conrad.kourovka_16_47`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1647/Conrad.lean#L75),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/16.47.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, a check by the Lean kernel, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof. The Notebook (arXiv:1401.0300v52, 14 December 2026) lists another solution, by Y. Jia, as an unverified AI solution; it does not list this one.

## Statement

There is a torsion-free abelian group `A` such that no lattice order on `A` that is invariant under translation is Archimedean. Archimedean means: if `nx ≤ y` for all natural numbers `n`, then `x ≤ 0`.

In the written sketch only: `A` can have cardinality `c^+`, the first cardinal after that of the continuum, and this is the smallest possible. A torsion-free abelian group with at most as many elements as the real line embeds in the real line and inherits an Archimedean order from it. So every example is uncountable and not finitely generated.

## The question

Kourovka Notebook 16.47, P. Conrad, communicated by V. M. Kopytov and N. Ya. Medvedev, 2006: does every torsion-free abelian group have an Archimedean lattice order? **Answer: no.** The question is answered as printed.

**Earlier work, by their record.** For groups with at most as many elements as the real line the answer is yes, as recorded by V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev. A problem list on ordered groups attributes the question to E. C. Weinberg, and J. Martinez had asked which groups have such an order.

## The idea

Divisibility restricts every possible lattice order: positive parts and absolute values respect divisibility by powers of a prime `p`, so the subgroup of elements that are divisible by all powers of `p` is closed under them. In a subgroup of a large rational vector space one can prescribe such subgroups, one prime for each condition. In this way the graphs of many linear maps `T_j` are made closed under absolute values. A group of this size has no total Archimedean order, by Hölder's theorem. So an Archimedean lattice order has two disjoint positive elements `a` and `b`, and the maps are chosen so rich that some `T_j` sends `b` to a multiple of `a`. Then the absolute values of `w + sa + tb` grow quadratically in one direction, but the triangle inequality allows only linear growth.

## What it means for us

- **More than asked:** the smallest possible size, in the written argument. **Other work,** as listed on their site: Y. Jia, X. Zhang and Y. Yang, [arXiv:2612.22106](https://arxiv.org/abs/2612.22106), 14 December 2026, have an example of the same size, with the sharp bound proved in Lean. We have not read that paper.
- **Our pages:** none, the subject is outside ours.
- **Next question:** none that we would take up.
