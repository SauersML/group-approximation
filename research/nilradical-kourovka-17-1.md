---
rg: 2
id: nilradical-kourovka-17-1
kind: claim
title: Some finite group is a union of proper subgroups of equal order that meet only in 1 and are not all abelian (Kourovka 17.1, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-17-1/),
[Lean theorem `Isaacs.notebook_17_1`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem171/Isaacs/Notebook.lean#L66),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/17.1.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

There is a finite group `G` with a family of subgroups, each different from 1 and `G` and all of the same order, such that every element `x ≠ 1` lies in exactly one of them and at least one of them is not abelian.

In the written sketch only: for every odd prime `p` there is such a group of order `p^18` with parts of order `p³`, and exactly `p²` of the parts are not abelian. In Lean the example is the one with `p = 3`, but the order is not part of the statement.

## The question

Kourovka Notebook 17.1, I. M. Isaacs (communicated by A. Abdollahi), 2010: does there exist a finite group partitioned by subgroups of equal order not all of which are abelian? **Answer: yes.**

**Earlier work, by their record.** Isaacs had non-abelian groups that are partitioned into abelian subgroups of equal order. V. Pannone studied restrictions on such partitions. By G. Cat's answer to Problem 15.26 at least one of the subgroups must be abelian, which agrees with this example.

## The idea

Let `K` be the field with `p³` elements. Start with a group on `K^6` whose product is twisted by a bilinear form, so that all lines over `K` are abelian subgroups; they partition the group. Rearrange these parts so that some of them together make up a set of rank one tensors `h ⊗ t`, sorted by `h`. The same set can be sorted by `t` instead, into subgroups of the same order. On these the twist does not vanish, and `p²` of them are not abelian.

## What it means for us

- **More than asked:** nothing for our subjects. It is a result about finite groups.
- **Other work:** A. Uyar (preprint of 15 December 2026, as listed on their page) gives a group of order 19683 = `3^9` with parts of order 27, exactly one of them not abelian, and proves that both orders are the smallest possible.
- **Next question:** none that we would take up.
