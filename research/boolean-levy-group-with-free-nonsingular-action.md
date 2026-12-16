---
rg: 2
id: boolean-levy-group-with-free-nonsingular-action
kind: claim
title: "Reported: some Levy group in which every element has order at most two acts freely and ergodically on a probability space, preserving null sets but no sigma-finite measure in the same class (Slutsky, constructed by AI)"
distinct_from:
  whirly-actions-products-and-uniform-whirliness: that is about actions that preserve a probability measure; this is about actions that only preserve null sets.
---
**Source.** Contributed by Konstantin Slutsky: *A Boolean Lévy group with a free nonsingular action*, <https://hexagonmath.org/abs/2610.00635v1>, 29 October 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "A mix of human-written and AI-generated text. Human understanding: all parts". The source says that GPT-6-Astra and GPT-6.1-sol constructed the example and helped with the writing, and that the author revised the draft substantially.

**What we checked** (16 December 2026). We read the introduction with the definitions and Theorem 9. We did not check the proof.

## Statement

A *Lévy group* is a Polish group with an increasing sequence of compact subgroups whose union is dense and whose measures concentrate: for a suitable metric, if sets `A_t` in the `t`-th subgroup have measure bounded away from 0, then the measure of every fixed neighbourhood of `A_t` tends to 1.

**Theorem 9.** There is a Lévy group `Q` in which every element has order at most two, and a Borel action of `Q` on a standard probability space `(Z, ν)` such that

1. every element of `Q` maps null sets to null sets;
2. the action is free (no element other than the identity fixes a point) and ergodic;
3. no `σ`-finite Borel measure with the same null sets as `ν` is invariant.

By the source, Glasner, Tsirelson and Weiss proved that a Lévy group acting by a Borel map and preserving a probability measure fixes almost every point. They asked whether it can have a nontrivial action that only preserves null sets. **The reported answer is yes.**

## What it gives us

- By the source, Lévy groups are extremely amenable: every continuous action on a nonempty compact Hausdorff space has a fixed point. If the result holds, this is not true for Borel actions that only preserve null sets: the action in Theorem 9 is free, so no point is fixed.
