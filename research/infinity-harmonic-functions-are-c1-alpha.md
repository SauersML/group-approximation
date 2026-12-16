---
rg: 2
id: infinity-harmonic-functions-are-c1-alpha
kind: claim
title: "Infinity-harmonic functions in every dimension d >= 3 have locally Hoelder continuous gradient, with an exponent that depends only on d (OpenAI)"
---

**ESTABLISHED (literature import)** by `infinity-harmonic-functions-are-c1-alpha-citation`. The result is OpenAI's, not ours.

A continuous function `u` on an open set of `R^d` is infinity-harmonic if it solves `sum_(i,j) u_i u_j u_ij = 0` in the sense of viscosity solutions.

**Theorem.** For every `d >= 3` there are `a` in `(0,1/3]` and `C` such that every bounded infinity-harmonic function `u` on the unit ball satisfies: on the ball of radius `1/2` the gradient exists, and the supremum of `|grad u|` plus the Hoelder seminorm of `grad u` with exponent `a` is at most
`C (sup u - inf u)`, with `sup` and `inf` over the unit ball.

**Corollary.** Infinity-harmonic functions on open sets of `R^d`, `d >= 3`, are continuously differentiable.

**What it does not say.** The exponent is not explicit. It cannot be larger than `1/3`, by the example `|x_1|^(4/3) - |x_2|^(4/3)` of G. Aronsson. Nothing is said about the boundary.

Source: OpenAI, *Uniform Interior C^{1,alpha} Estimates for Infinity-Harmonic Functions*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Uniform-Interior-C1alpha-Estimates-for-Infinity-Harmonic-Functions-October-4-2026
