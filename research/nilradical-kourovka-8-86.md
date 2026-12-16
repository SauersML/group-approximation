---
rg: 2
id: nilradical-kourovka-8-86
kind: claim
title: A noncompact locally compact locally nilpotent group whose proper closed subgroups are all compact is abelian (Kourovka 8.86, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-8-86/),
[Lean theorem `Charin.kourovka_8_86`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem886/Kourovka886/Theorem.lean#L22),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/8.86.md).
Their record gives credit for earlier work to V. M. Poletskikh, V. S. Charin and S. S. Shestakov (earlier cases), I. V. Protasov (spaces of closed subgroups).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G` be a Hausdorff locally compact group that is not compact and in which every finitely generated subgroup is nilpotent. If every proper closed subgroup of `G` is compact, then `G` is abelian.

## The question

Kourovka Notebook 8.86 (arXiv:1401.0300v52), V. S. Charin ("well-known problem"), 1982: the same. **Answer: yes,** as printed. Before, this was known under additional assumptions (Poletskikh, Charin, Shestakov).

## The idea

Suppose `G` is not abelian. Every finitely generated subgroup has compact closure, and the commutator subgroup must be dense. Then the compact normal subgroups are dense together. Local nilpotence and Baire's theorem bound all commutators `[x, y, ..., y]` of a fixed length by one compact set. Suitable `k` and `g` with `g, ..., g^n` far away break this bound.

## What it means for us

- **More than asked:** no.
- **Our pages:** none. The discrete case is old: an infinite locally nilpotent group whose proper subgroups are finite is a Prüfer group. Without local nilpotence this fails (Tarski monsters).
- **Next question:** none that we would take up.
