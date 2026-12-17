---
rg: 2
id: slowly-growing-range-allows-stationary-without-gibbs
kind: claim
title: "On Z^d, d >= 29, a reversible spin system with bounded place-dependent couplings, rates between two positive constants and range (log|x|)^(1/d) can have a stationary measure that is not a Gibbs measure"
distinct_from:
  bounded-couplings-allow-stationary-without-gibbs: "That is the question for systems that look the same everywhere, with one finite range. Here the couplings depend on the place and the range grows, slowly and without bound."
  log-couplings-allow-stationary-without-gibbs: "There the range is finite and the couplings grow like log |v|, for d >= 4. Here the couplings are bounded and the range grows, for d >= 29."
---

**OPEN (17 December 2026). A complete written proof exists:** `research/artifacts/drafts-1217/slowly-growing-range-allows-stationary-without-gibbs-draft.md`.

- **The couplings depend on the place.** Nothing is said about homogeneous systems, such as the nearest-neighbour Ising model with one constant.
- **The range is not finite.** It grows like `(log|x|)^(1/d)`. So this answers neither the question with finite range (for that see `finite-range-allows-stationary-without-gibbs`) nor the homogeneous version, `bounded-couplings-allow-stationary-without-gibbs`.
- **The readers are AI agents.** Three of them read the whole proof by hand, each with the verdict "correct". After that only wording was changed; one of the three has compared the version with the final wording. No human expert has read it, no machine has checked it.
- **Whether it is new is not settled.** A few web searches found nothing it follows from.

## Statement

For every `d >= 29` there is an energy `H` on `{-1,1}^(Z^d)`, with couplings that depend on the place, such that the spin system with the rates `c(x,σ) = exp(-(H(σ^x)-H(σ))/2)` has these properties:

- `c <= c(x,σ) <= C` for two positive constants, and `sup_x Σ_u sup_σ |c(x,σ^u) - c(x,σ)|` is finite;
- `H(σ^x) - H(σ)` depends only on the spins at distance at most `C (1+log(1+|x|))^(1/d)` from `x`;
- there is a stationary measure that is not a Gibbs measure for `H`.

The system is reversible for each of its Gibbs measures.

## The idea

Spins are tied together in blocks, and the blocks sit on the edges of a tree that is drawn into `Z^d`. The sign of a block lives very long, and longer the farther out it is. At a vertex the product of the signs is wanted to be 1; where it is not, there is a kink. A kink walks along the tree. If kinks are fed in far away, at a fixed total rate, they are so thin that most of them reach the root before they meet another one. So the root sees a steady current, and no Gibbs measure has one.

## Why the range grows here, and what is missing

A sign at distance `r` must survive for a time of the order of a power of `r`. With bounded energy differences this takes a block of at least about `log r` spins, and in the blocks used here every spin feels all the others. *Missing for finite range:* blocks of about a power of `log r` spins with finite range, for example cold strips or tubes, for which the two lemmas on single blocks hold. The rest of the proof uses nothing else about the blocks.

*Added on 17 December 2026:* for `d >= 5` there is now an example with finite range, by a different proof: `finite-range-allows-stationary-without-gibbs`. It uses cold tubes, and an entropy inequality in place of the comparison used here.

## Nearest results

P. Lammers and F. Toninelli, arXiv:2211.01033, have such measures on regular trees, for couplings that grow. On `Z^d`: `log-couplings-allow-stationary-without-gibbs`.
