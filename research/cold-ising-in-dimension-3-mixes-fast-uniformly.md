---
rg: 2
id: cold-ising-in-dimension-3-mixes-fast-uniformly
kind: claim
root: true
title: "In a cube with all-plus boundary, Glauber dynamics for the Ising model mixes in time C exp(C (log L)^2), with one constant C for all low temperatures and all side lengths L (open, with a draft of a proof)"
distinct_from:
  cold-ising-plus-boundary-mixes-fast-in-dimension-3: "That page gives the bound L^(cβ) for each large β and all L that are large depending on β. Here the constant does not depend on β and L is arbitrary, at the price of a square of the logarithm in the exponent."
  ising-plus-boundary-mixes-fast-in-higher-dimensions: "That is the open question for every dimension from 3 on and every temperature."
---

**OPEN.** **A written proof exists; nobody but its author has read it.** The draft is `research/artifacts/drafts-1217/cold-ising-in-dimension-3-mixes-fast-uniformly-draft.md`. It was written by an AI agent. Until a reader has confirmed it, nothing on this page counts as proved.

**In plain words.** At low temperature a block of minus spins inside a sea of plus spins disappears quickly. How quickly could depend on how cold it is. The claim is that in dimension 3 one bound serves for all low temperatures at once, however cold.

## Statement

**To be proved.** There are absolute constants `β_0` and `C` such that for all `β ≥ β_0` and all `L ≥ 1` the following holds. Consider the Ising model on `{1..L}^3` at inverse temperature `β`, with all spins outside equal to plus, and let each spin be drawn anew at rate one from its conditional law given its neighbours. Then the mixing time is at most `C exp(C (log L)^2)`.

## Why it matters

R. Gheissari and A. Sly (https://arxiv.org/abs/2605.08052, section 1.2) study the dynamics from a random start in which each spin is plus with a probability close enough to 1. Their Theorem 3 describes, in every dimension `d ≥ 2`, how it finds the plus phase, under Assumption 1.2: for all `β > β_0` and all `L ≥ 1` the mixing time with plus boundary is at most `C exp((log L)^C)`, with `C` independent of `β`. They prove this assumption for `d = 2`. The statement here is this assumption for `d = 3`. If it is proved, their Theorem 3 applies there. That theorem is theirs.

## The idea

- **Boxes that are small for their temperature, `L ≤ e^(β/4)`.** During the time that matters no spin ever turns against the majority of its neighbours. So the dynamics is the one at temperature zero, which removes the minus spins layer by layer in a time of order `L^4`.
- **Larger boxes.** Here `β ≤ 4 log L`. The bound `L^(cβ)` of `cold-ising-plus-boundary-mixes-fast-in-dimension-3` is then at most `exp(4c (log L)^2)`. One only has to see that its proof works for all `L ≥ e^(β/4)`.

**Status.** The draft was written by an AI agent on 2026-12-17. Nobody else has read it yet. arXiv was not searched for earlier work.
