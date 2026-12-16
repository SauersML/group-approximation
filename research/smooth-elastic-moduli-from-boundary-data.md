---
rg: 2
id: smooth-elastic-moduli-from-boundary-data
kind: claim
title: "On a bounded smooth domain in R^3, smooth isotropic elastic moduli lambda, mu with mu > 0 and 3 lambda + 2 mu > 0 are determined by the displacement-to-traction map (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Global-Uniqueness-for-the-Smooth-Isotropic-Elasticity-Inverse-Problem-September-24-2026/article.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `Ω` be a bounded connected domain in `R^3` with smooth boundary. Let `λ, μ` be real functions, smooth up to the boundary, with `μ > 0` and `3λ + 2μ > 0` on the closure of `Ω`. For a displacement `f` of the boundary let `u` be the solution of `div σ = 0` with `u = f` on the boundary, where `σ = λ (div u) I + μ (∇u + (∇u)^T)`. The displacement-to-traction map sends `f` to the force `σ n` on the boundary, in the weak sense. If two pairs `(λ_1, μ_1)` and `(λ_2, μ_2)` have the same map, then `λ_1 = λ_2` and `μ_1 = μ_2` in all of `Ω`.

**The question it answers.** Whether static measurements on the whole boundary determine both elastic moduli in dimension three. Nakamura and Uhlmann had claimed this in general; their corrected theorem needs the gradients of both `μ_j` to be small. In dimension two it was proved by Imanuvilov and Yamamoto.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The theorem is for smooth moduli and uses measurements on the whole boundary.
