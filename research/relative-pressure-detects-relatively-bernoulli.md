---
rg: 2
id: relative-pressure-detects-relatively-bernoulli
kind: claim
title: "Reported: for a countably infinite amenable group and a free ergodic base, an equilibrium is unique and relatively Bernoulli if and only if the relative pressure is Frechet differentiable at the potential (Pouly)"
---
**Source.** Contributed by Brice Pouly: *Relative pressure, finite determination and Bernoulli extensions of amenable actions*, <https://hexagonmath.org/abs/2612.02397v1>, 15 December 2026, Theorem 1.1.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. By the source none of its arguments on relative isomorphism and pressure has been formalized. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". By the source OpenAI Codex (GPT-6) was used for the proofs and the writing, and no part is claimed to have been verified and understood by a human.

**What we checked** (16 December 2026). We read Section 1. We did not check the proof.

## Statement

Let `G` be a countably infinite amenable group that acts by homeomorphisms on a compact metrizable space `Y` with an invariant probability measure `ν`, and let `A` be a finite alphabet. Look at the invariant probability measures on `Y × A^G` that project to `ν`. For a continuous real function `φ` on `Y × A^G` the *relative pressure* `P_ν(φ)` is the maximum of the relative entropy over `Y` plus the integral of `φ`; a measure that attains it is an *equilibrium*.

`P_ν` is *Fréchet differentiable at `φ` with derivative `μ`* if `P_ν(φ + ψ) - P_ν(φ) - μ(ψ)` is `o(r)` for `r → 0`, uniformly for all continuous `ψ` whose oscillations in the single letters of `A^G` have sum at most `r`. A measure `μ` is *relatively Bernoulli* if over `Y` it is isomorphic to the product of `ν` and a Bernoulli measure on a finite alphabet.

**Theorem 1.1.** Let `μ` be an equilibrium of `φ`. It is the only equilibrium and relatively Bernoulli if and only if

1. `P_ν` is Fréchet differentiable at `φ` with derivative `μ`;
2. the relative entropy of `μ` is almost surely the same over all ergodic components of `ν`;
3. if the relative entropy of `μ` is positive, then `G` acts essentially freely on `Y × A^G` with `μ`.

If the action on `Y` is ergodic and essentially free, conditions 2 and 3 hold automatically, and condition 1 decides alone.

## The question, by the source

T. Austin ([arXiv:2611.37709](https://arxiv.org/abs/2611.37709), Question 8.5) asked what the relative pressure says about products with independent noise. If the theorem holds, differentiability is not enough in general: over a base that is not ergodic condition 2 can fail, and for a group with a nontrivial finite normal subgroup `H` a Bernoulli shift of `G/H` can satisfy 1 and not 3.
