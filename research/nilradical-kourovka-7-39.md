---
rg: 2
id: nilradical-kourovka-7-39
kind: claim
title: In Mennicke's presentations over PSL_2(p) the kernel has finite abelianization for every parameter only if p is 2, 3 or 5, and an integer determinant decides each single case (Kourovka 7.39, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-7-39/),
[Lean theorem `K739.exact_result`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem739/K739/Exact.lean#L8),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/7.39.md).
Their record gives credit for earlier work to H. Behr, J. Mennicke and J. G. Sunday (presentations of the projective group), F. Grunewald, H. Helling and J. Mennicke (the triangle group), D. Matei and A. I. Suciu (homology of subgroups of finite index), and two papers on the representation on pairs of points (Heide, Saxl, Tiep, Zalesski; Long, Plaza, Sin, Xiang).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `p` be a prime, `s ≠ 0` modulo `p`, `t = 2/s`, and

`G = < a, b | a^p = b^2 = (ab)^3 = (a^s b a^t b)^2 = 1 >`.

Let `N` be the kernel of the map from `G` to the permutations of the projective line over `F_p` with `a: x ↦ x+1` and `b: x ↦ -1/x`.

1. `N/[N,N]` is finite for every `s ≠ 0` if and only if `p` is 2, 3 or 5.
2. For each `p` and `s` there is an explicit integer matrix `M`, with one column for each ordered pair of points of the projective line, such that `N/[N,N]` is finite if and only if `det(M^T M) ≠ 0`.

**In the written sketch only:** the image of `G` is `PSL_2(p)`. For `p ≥ 7` the parameter `s = 1` gives infinite abelianization: there the last relation follows from the others, and `G` is the triangle group (2,3,p). By a computation of theirs outside Lean the example in the Notebook for `p = 41` is not right: for both `s` with `s^2 = 2` the abelianization is finite.

## The question

Kourovka Notebook 7.39(a), (b) (arXiv:1401.0300v52), J. Mennicke, 1980: (a) are there infinitely many primes `p` for which `N/[N,N]` is finite for every parameter? (b) Is there an arithmetic condition on the parameter which ensures that it is finite? **Answer: (a) no, only 2, 3 and 5. (b) yes, in the sense of point 2.** The matrix grows with `p`, so this is a computation for each case and not a congruence condition. The Notebook says that for `p = 43` the abelianization is finite for every parameter; this contradicts point 1.

## The idea

`N/[N,N]` is finite if and only if every way to extend the action of `G` on a rational space of functions by translations is the obvious one. It is enough to test one space, the functions on ordered pairs of points of the projective line, and there the relations become linear equations with integer coefficients.

## What it means for us

- **More than asked:** the exact list of primes, and a test that is necessary and sufficient.
- **Our pages:** none directly.
- **Next question:** part (a) without the degenerate parameters. For `s = 1, 2, -1, -2` the last relation is superfluous (for `s = 1` this is in their sketch, the others are the same relation up to conjugation and inverse). Are there infinitely many `p` such that `N/[N,N]` is finite for all other `s`? This is perhaps what Mennicke had in mind. We have not searched for an answer.
