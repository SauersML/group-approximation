---
rg: 2
id: nilradical-kourovka-21-13
kind: claim
title: Some subgroup of the group of integer sequences has a free abelian dual of the largest possible rank (Kourovka 21.13, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-21-13/),
[Lean theorem `MaxDual.kourovka_21_13`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem2113/Dual.lean#L72),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/21.13.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

The group `Z^ω` of all integer sequences has a subgroup `G` such that `Hom(G, Z)` is a free abelian group of rank `2^(2^ℵ_0)`.

In the construction, not in the final statement: `G` consists of the sequences that converge 2-adically to an ordinary integer along every ultrafilter on the natural numbers, and the limits along the ultrafilters form a basis of `Hom(G, Z)`.

## The question

Kourovka Notebook 21.13, G. M. Bergman, 2026 (Question 11 of his paper in Portugaliae Math. 69 (2012)): a subgroup with free dual of rank `2^ℵ_0` was known; is there one with a free dual of larger rank, the largest possible being `2^(2^ℵ_0)`? **Answer: yes, with the largest possible rank.** The question is answered as printed.

## The idea

Every ultrafilter gives a homomorphism `G → Z`, the limit. Different ultrafilters are separated by sets, so these homomorphisms are independent, and there are `2^(2^ℵ_0)` ultrafilters. They also span. Let `h` be any homomorphism. If `h` were not zero on infinitely many disjoint parts of the index set, one could add up multiples by fast growing powers of 2 over any subfamily and would get uncountably many different integers. So the index set splits into finitely many parts that `h` cannot see divided any further. On such a part the sets seen by `h` form an ultrafilter, and `h` is a multiple of its limit there.

## What it means for us

- **More than asked.** The largest rank, and an explicit basis in the proof.
- **Our pages.** None; the subject is outside ours.
- **Next question.** None that we would take up.
