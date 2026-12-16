---
rg: 2
id: nilradical-kourovka-2-28
kind: claim
title: Every bi-ordered group embeds, with its order, in a group in which every partial bi-order extends to a total one (Kourovka 2.28, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-2-28/),
[Lean theorem `K228.answer`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem228/K228.lean#L18),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/2.28.md).
Their record gives credit for earlier work to M. Ohnishi (the criterion), V. M. Kopytov (free groups, by formal power series) and M. Lupini (a related argument for Thompson's group `F'`).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be a group with a total order that is kept by multiplication from both sides. Then there are a group `H` with such an order and an injective homomorphism `G → H` that preserves the order, and `H` is *pro-orderable*: every partial order on `H` that is kept by multiplication from both sides extends to a total order that is kept by multiplication from both sides.

## The question

Kourovka Notebook 2.28 (arXiv:1401.0300v52), A. I. Kokorin, 1967: can every orderable group be embedded in a pro-orderable group? (Such groups are also called O*-groups.) **Answer: yes,** as printed. Kopytov (1998) had proved it for free groups.

## The idea

By a criterion of Ohnishi the group `H` is pro-orderable if for all `u, v` that are products of conjugates of one element `a ≠ 1`, some product of conjugates of `u` is also a product of conjugates of `v`. So one adds, for all pairs `u, v` at once, new elements that make such a common product. The new elements are functions on an ordered set, with well-ordered support, together with shifts of this set. Two positions are moved in opposite directions, and this leaves enough room to correct `u` to `v`. The old order is kept. Repeat this countably often and take the union.

## What it means for us

- **More than asked:** the embedding keeps any given order of `G`, and there is no restriction on the size of `G`.
- **Our pages:** an embedding theorem carries every bad property that passes to larger groups. Two short remarks of ours. (1) If `G` is countable, `H` can be countable: Ohnishi's criterion asks for one witness for each pair, so add witnesses to `G` inside `H`, countably often. (2) `bi-orderable-group-that-is-not-mf` gives a countable bi-orderable group that is not MF. Subgroups of MF groups are MF. So some countable pro-orderable group is not MF. In the same way: if all countable pro-orderable groups are sofic, then all bi-orderable groups are sofic. So for questions of approximation the stronger order property does not help.
- **Next question:** if `G` is finitely generated, can `H` be finitely generated too? Their `H` is a union of infinitely many steps. We have not searched for an answer.
