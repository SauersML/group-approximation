---
rg: 2
id: fundamental-groups-of-ii1-factors-are-polishable
kind: claim
title: "Reported: the fundamental groups of separable II_1 factors are exactly the Polishable Borel subgroups of the positive reals (Peng)"
---
**Source.** Contributed by Xuyang Peng: *The range of the fundamental group for II_1 factors and orbit relations*, <https://hexagonmath.org/abs/2612.02784v1>, 16 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorems A and B, Corollary C and the introduction. We did not check the proof.

## Statement

For a II_1 factor `M` let `F(M)` be the group of all `a > 0` such that `M` is isomorphic to its amplification `M^a`; for an ergodic probability measure preserving equivalence relation `R` with countable classes define `F(R)` in the same way. A subgroup of the positive reals is *Polishable* if some Polish group topology on it generates its Borel structure.

There is one countable group `Δ` such that for every subgroup `H` of the positive reals the following are equivalent (Theorem A):

1. `H` is Borel and Polishable;
2. `H = F(M)` for some separable II_1 factor `M`;
3. `H = F(R)` for some such relation `R`;
4. some free ergodic probability measure preserving action of `Δ` has orbit relation `R` and crossed product `M` with `F(R) = F(M) = H`.

That fundamental groups are Borel and Polishable is a theorem of Popa and Vaes. The new part is that every such subgroup occurs. The paper names Popa-Vaes, Remark 2.2, and Vaes, Problem I, as sources of the question.

## What it gives us

- A complete answer to which groups of scales occur, with one group `Δ` for all of them. By the paper `Δ` contains an infinite subgroup with property (T).
- Not decided there: whether the free group `F_∞` alone realizes all these subgroups.
- It does not say which of these factors embed into an ultrapower of the hyperfinite factor.
