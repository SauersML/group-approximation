---
rg: 2
id: log-sobolev-for-subgaussian-log-concave
kind: claim
title: "A centred log-concave density on R^n whose linear functions are a-subgaussian satisfies a logarithmic Sobolev inequality with constant C a^2, C independent of n (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A dimension-free logarithmic Sobolev inequality for subgaussian log-concave measures*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-dimension-free-logarithmic-Sobolev-inequality-for-subgaussian-log-concave-measures-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There is an absolute constant `C` such that the following holds for every `n >= 1` and `a > 0`. Let `X` be a random vector in `R^n` with mean zero and a log-concave density, and suppose that the expectation of `exp(<X, v>^2 / a^2)` is at most 2 for every unit vector `v`. Let `μ` be the law of `X`. Then for every smooth function `f` with compact support

    ∫ f^2 log f^2 dμ - (∫ f^2 dμ) log(∫ f^2 dμ)  <=  C a^2 ∫ |∇f|^2 dμ.

**Transport.** Corollary 1.2 of the paper: under the same hypotheses the squared Wasserstein distance `W_2(ν, μ)^2` is at most `C a^2` times the relative entropy of `ν` with respect to `μ`, for every probability measure `ν` with finite second moment.

**The question it answers.** A conjecture of Bizeul (Conjecture 2 of a paper first posted in 2023, in the Journal of Functional Analysis since 2026), for centred laws with a density. That such a bound on linear functions is necessary, up to constants, follows from Herbst's argument. Known before were constants that grow with the dimension, of order `n a^2` from Bobkov's criterion and `√n a^2` from Bizeul, and the dimension-free bound for rotationally invariant log-concave laws (Bizeul).

**What it gives us.** No page of ours uses the theorem yet.
