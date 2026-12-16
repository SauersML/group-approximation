---
rg: 2
id: nilradical-kourovka-19-26
kind: claim
title: Hamidoune's lower bound for the products with two representations holds in every group (Kourovka 19.26, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-19-26/),
[Lean theorem `Hamidoune.kourovka_19_26`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1926/Hamidoune.lean#L15),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/19.26.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `A` and `B` be finite subsets of a group with at least two elements each. Let `D` be the set of elements that can be written as `ab` with `a ∈ A`, `b ∈ B` in at least two ways. Then

`|A| + |B| − |AB|/2 − |D|/2 ≤ max{2, |gH| : gH ⊆ D}`,

where the maximum runs over all left cosets of subgroups that are contained in `D`.

## The question

Kourovka Notebook 19.26, Y. O. Hamidoune, communicated by W. Dicks, 2018. The Notebook says that the inequality is proved for abelian groups (their record names D. J. Grynkiewicz). **Answer: yes, for all groups.** The question is answered as printed.

## The idea

Fix the set `D` once and for all and count the pairs whose product lies outside `D`. Take a counterexample that is extremal for this fixed set. In it, every row and every column of the multiplication table has at most one cell outside `D`. Take a product outside `D` that occurs once and shift the two factors against each other by one element, in the two opposite ways. This product stays unique in both new tables, and on average the two are as good as the old one, so both are extremal again. One of them has a smaller second factor, a contradiction. If all products lie in `D`, Kemperman's classical bound is enough.

## What it means for us

- **More than asked.** The abelian case was known; the new point is that the set `D` stays fixed while the factors change.
- **Our pages.** None about product sets with two representations.
- **Next question.** The same for products with at least `t` representations, for every `t ≥ 3`, in groups that are not abelian.
