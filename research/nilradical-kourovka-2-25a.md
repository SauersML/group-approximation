---
rg: 2
id: nilradical-kourovka-2-25a
kind: claim
title: A group has only finitely many bi-orders exactly when finitely many sets, built from single subgroups and real characters, arise in it (Kourovka 2.25(a), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-2-25a/),
[Lean theorem `K225.kourovka_2_25a`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem225a/K225/Theorem.lean#L59),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/2.25a.md).
Their record gives credit for earlier work to K. Iwasawa (convex subgroups and real characters), A. I. Kokorin and V. M. Kopytov (building orders from classes of jumps), N. Ya. Medvedev and M. Lupini (examples with prescribed numbers of orders).

**Status.** This is part (a) of the problem. Part (b) was answered in 1971 by R. N. Buttsworth, so no part stays open. Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

A *bi-order* is a total order that is kept by multiplication from the left and from the right. Let `G` be any group.

Call a subgroup `H` *possible* if for every finite set `F` of nontrivial elements there is a set `S ⊂ G` without 1 that is closed under products and under conjugation by `G`, contains `xh` whenever it contains `x ∉ H` and `h ∈ H`, and contains `x` or `x^-1` for every `x ∈ F`.

For a possible `H` take a homomorphism `χ: H → R` that is not zero, is zero on every conjugate of `H` that is strictly smaller than `H`, and whose positive elements `{h ∈ H : χ(h) > 0}` are mapped to themselves by every `g` with `gHg^-1 = H`. Let `D(H,χ)` be the union of all conjugates of `{h ∈ H : χ(h) > 0}`.

1. `G` has finitely many bi-orders (perhaps none) if and only if there are finitely many different sets `D(H,χ)`.
2. `G` has at least one and only finitely many if and only if, in addition, the subgroup `H = G` is possible.

## The question

Kourovka Notebook 2.25(a) (arXiv:1401.0300v52), L. Fuchs, recorded by A. I. Kokorin, 1967: describe the groups that can be ordered (from both sides) in only finitely many ways. **Answer: the criterion above, for all groups.** It is a description by a test, not a list of groups, and it gives no algorithm. Part (b) was answered by R. N. Buttsworth in 1971: some groups have countably many bi-orders.

## The idea

An order is the set `P` of its positive elements. Each set `D(H,χ)` is the difference of two such sets: one can turn the sign on `D` and keep it elsewhere. And each `P` is a union of sets `D(H,χ)`: around a positive `t` take the smallest convex subgroup that contains it and compare powers with powers of `t`; this gives a real character. So finitely many orders give finitely many differences, and finitely many sets give finitely many unions.

## What it means for us

- **More than asked:** with `n` orders and `m` sets the two inclusions in their proof give `m ≤ n(n-1)` and `n ≤ 2^m`.
- **Our pages:** `how-many-orders-can-be-told-apart` and `free-group-orders-infinite-hausdorff-dimension` measure how many orders there are when there are infinitely many. For left orders the finite case is a classical theorem of Tararin.
- **Next question:** which finite numbers of bi-orders occur for finitely generated groups? Medvedev and Lupini build groups with prescribed numbers; we have not checked which of their groups are finitely generated.
