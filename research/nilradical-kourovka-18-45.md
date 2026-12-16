---
rg: 2
id: nilradical-kourovka-18-45
kind: claim
title: The derived length of a finite p-group of maximal class is at most logarithmic in the number of different derived subgroups of the terms of its lower central series (Kourovka 18.45, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-18-45/),
[Lean theorem `K1845.answer`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem1845/K1845/Theorem.lean#L32),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/18.45.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `G` be a group of order `p^n`, `p` prime, of nilpotency class `n − 1`. Let `G = γ_1 ≥ γ_2 ≥ …` be the lower central series and let `s` be the number of different subgroups among the derived subgroups `γ_i'` with `i ≥ 2`, the trivial one included. Then the derived length of `G` is at most `4(⌊log_2(s + 2)⌋ + 1) + 2`.

## The question

Kourovka Notebook 18.45, T. M. Keller, 2014: let `G` be a finite `p`-group of maximal class all of whose irreducible characters are induced from linear characters of normal subgroups. Let `S` be the set of the derived subgroups of the members of the central series of `G`. Is the derived length bounded by a logarithm of `|S|`? **Answer: yes**, and the condition on the characters is not needed. The question is answered as printed: `s` counts a part of `S`, and the bound grows with `s`.

**Earlier work, by their record.** Under the condition on the characters, T. M. Keller, D. Ragan and G. T. Tims proved a linear bound, and T. Bonner and L. Wilson ([doi](https://doi.org/10.1142/S0219498813501454)) a better one that is still linear. T. Bonner also has a logarithmic bound with one more parameter, the size of gaps between character degrees; by examples of M. C. Slattery ([article](https://link.springer.com/article/10.1007/s00013-015-0836-4)) this parameter can grow even when there are only three degrees. The other names stand for tools: R. Shepherd, A. Vera-López and G. A. Fernández-Alcober for the coefficients of commutators, A. Caranti, S. Mattarei and M. F. Newman for graded Lie algebras of maximal class.

## The idea

In a group of maximal class every normal subgroup inside `γ_2` is a term of the series, so `γ_i' = γ_{f(i)}` for a function `f`. It takes only `s` values. So it is constant on some stretch of length `s` near the beginning, with value `F`. There many commutators vanish. In suitable coordinates the commutators satisfy the recurrence of Pascal's triangle. Zeros in one column then spread, and columns of binomial coefficients modulo `p` are linearly independent as long as one stays below `p`. This shows that `f` takes a new value in every interval of length `F`. So the group has at most `(s+1)F` steps below `p`, and an argument with `p`-th powers handles what lies beyond. After about `(s+1)²F` steps the series has become abelian. Taking derived subgroups doubles the position in the series each time, and this gives the logarithm.

## What it means for us

- **More than asked:** no condition on the characters, and explicit constants. The written proof has the slightly better bound `4⌈log_2(s+1)⌉ + 2`.
- **Our pages:** none, the subject is outside ours.
- **Next question:** none that we would take up.
