---
rg: 2
id: nilradical-kourovka-18-3
kind: claim
title: A product of two subgroups whose centres have finite index need not have a metabelian subgroup of finite index (Kourovka 18.3, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-18-3/),
[Lean theorem `Amberg.kourovka_18_3`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem183/Amberg/Notebook.lean#L8),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/18.3.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

There are a group `G` and subgroups `A`, `B` such that

1. every element of `G` is a product `ab` with `a ∈ A` and `b ∈ B`;
2. the centre of `A` has finite index in `A`, and the centre of `B` has finite index in `B`;
3. no subgroup of finite index in `G`, normal or not, is metabelian.

In the written sketch only: `B` is abelian, the centre of `A` has index at most 25, and `G` is built from vector spaces over the field with five elements.

## The question

Kourovka Notebook 18.3, B. Amberg, 2014: let `G = AB` with `A` and `B` central-by-finite. By a theorem of N. Chernikov `G` is soluble-by-finite. Is it metabelian-by-finite? **Answer: no**, and by the written sketch not even when one factor is abelian. The question is answered as printed. By a theorem of Itô, `G` is metabelian if both factors are abelian.

**Earlier work, by their record.** Y. P. Sysak and J. S. Wilson have positive answers for linear and for residually finite groups `G`, and D. I. Zaitsev has results on products with one abelian factor. S. Eberhard and P. Shumyatsky are named for a tool: they used a related tensor construction for a question on nilpotency class.

## The idea

On an infinite-dimensional tensor product `T = U ⊗ V` over the field with five elements take two alternating forms: `P`, which depends only on a two-dimensional image of `T`, and `D`, which is `P` with the two inputs from `V` exchanged. The group is made so that inside `A` the commutator is given by `P`. So the centre of `A` has index at most 25. The commutators of `U` with `V`, on the other hand, land in a copy of `T` on which the commutator is given by `D`, and this form does not become small on subgroups of finite index. Given such a subgroup `H`, two different basis vectors lie in the same cosets of `H`. Their difference gives three elements `x, y, z` of `H` such that `[x,y]` and `[x,z]` do not commute.

## What it means for us

- **More than asked:** one factor can be abelian (in the sketch). The obstruction works in every subgroup of finite index, not only in normal ones.
- **Our pages:** none on products of two subgroups. The group is soluble-by-finite, so it is amenable and hence sofic.
- **Next question:** none that we would take up.
