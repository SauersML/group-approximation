---
rg: 2
id: explicit-game-with-nonhyperlinear-solution-group
kind: claim
title: "Reported: an explicit system of linear equations over F_2 with three variables in each equation has a solution group that is not hyperlinear (Wang and Zhou)"
distinct_from:
  standard-form-qa-witness-iff-nonhyperlinear-group: that is an equivalence between a correlation and the existence of some non-hyperlinear group; this is one explicit system.
  linear-system-of-232-equations-separates-quantum-models: that is a much smaller explicit system, from Brin's group 2V; this one is very large and comes from a general way to embed a group into a solution group.
  manzoor-irs-quantum-value-gap: that is a gap for strategies from invariant random subgroups; this is a gap between finite-dimensional and commuting strategies for an explicit linear system.
---
**Source.** Contributed by Junkai Wang and Yizhuo Zhou: *An Explicit Game with a Non-Hyperlinear Solution Group*, <https://hexagonmath.org/abs/2612.02054v4>, version 4, 15 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. The source says that an AI system was used extensively for exploration, proofs and text, and that the authors understand some parts. It also says that Lean 4 was used to check the fixed construction and the quantitative results, while the general embedding theorem is proved on paper only. We have not looked at the Lean files. The text has a licence that forbids its use for training AI models (HEX NOAI 1.0); this page has only our own words and a link.

**What we checked** (16 December 2026). We read Theorem 1.1, Proposition 10.2, the outline of the construction and the introduction. We did not check the proof.

## Statement

The paper gives rules that write down one finite system of linear equations over the field with two elements. It has `3M` equations with exactly three variables in each, and the right side is 1 in exactly one equation. `M` is a number fixed by the rules, at least `2^278`, so nobody can write the system out in full.

Let `Γ` be the solution group of the system and `J` its central element of order at most two. Then `J ≠ 1`, but every homomorphism from `Γ` to the unitary group of a tracial ultraproduct of matrix algebras sends `J` to 1. So `Γ` is not hyperlinear.

In the game that belongs to the system a referee picks an equation and one of its variables, all pairs with the same probability. Without entanglement the best winning probability is `1 - 1/(9M)`. With finite-dimensional entanglement it stays below 1 by a fixed amount, which is smaller than `10^-84` (Proposition 10.2). With commuting operators it is 1.

## What it gives us

- Another explicit system, neither the first nor the smallest. The paper itself names an earlier one with 1,417,152 equations and a Lean proof (Gao, Yu and Zhi, arXiv:2610.10248). Our page `linear-system-of-232-equations-separates-quantum-models` has one with 232 equations. New here are the way to embed a group into a solution group and the estimates for its generators.
- It is an instance of the correspondence in `standard-form-qa-witness-iff-nonhyperlinear-group`.
- We found no explicit positive lower bound for the gap in the parts that we read.
