---
rg: 2
id: nilradical-kourovka-8-59
kind: claim
title: A locally compact locally nilpotent group whose proper closed normal subgroups are all compact has a compact open normal subgroup (Kourovka 8.59, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-8-59/),
[Lean theorem `Protasov.kourovka_8_59`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem859/Kourovka859/Theorem.lean#L20),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/8.59.md).
Their record gives credit for earlier work to I. V. Protasov (simple locally compact groups), R. Cluckers, Y. Cornulier, N. Louvet, R. Tessera and A. Valette (a related reduction), B. H. Neumann (coverings by cosets).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be a Hausdorff locally compact group in which every finitely generated subgroup is nilpotent. If every proper closed normal subgroup of `G` is compact, then `G` has a normal subgroup that is compact and open.

## The question

Kourovka Notebook 8.59 (arXiv:1401.0300v52), V. M. Poletskikh and I. V. Protasov, 1982: does `G` contain an open compact normal subgroup? **Answer: yes,** as printed.

## The idea

Suppose not. Then the compact normal subgroups together are dense, and so are their commutators of every length. One can find elements `g` such that `g, g^2, ..., g^m` avoid any finite number of cosets of proper open subgroups. With such `g` and a suitable `k` a long commutator `[k, g, ..., g]` leaves a given compact set. On the other hand local nilpotence and Baire's theorem keep all these commutators in one compact set.

## What it means for us

- **More than asked:** no.
- **Our pages:** none. It is about topological groups; for discrete groups the statement is empty.
- **Next question:** none that we would take up.
