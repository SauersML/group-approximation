---
rg: 2
id: sharp-matrix-lieb-thirring-in-dimension-one
kind: claim
title: "The sharp one-dimensional Lieb-Thirring constant for 1/2 < gamma < 3/2 is the one-bound-state constant, also for matrix potentials of every size (OpenAI)"
---

**ESTABLISHED (literature import)** by `sharp-matrix-lieb-thirring-in-dimension-one-citation`. The result is OpenAI's, not ours.

Let `1/2 < gamma < 3/2`, let `m >= 1`, and let `W` be a measurable function from the real line to the positive semidefinite Hermitian `m x m` matrices such that the integral of `tr(W^(gamma + 1/2))` is finite. Let `H = -d^2/dx^2 - W` on functions with values in `C^m`.

**Theorem.** The sum of `|lambda|^gamma` over all negative eigenvalues `lambda` of `H`, with multiplicity, is at most `C_gamma` times the integral of `tr(W(x)^(gamma + 1/2))`, where

    C_gamma  =  ((gamma - 1/2)/(gamma + 1/2))^(gamma - 1/2)  Gamma(gamma + 1) / (sqrt(pi) Gamma(gamma + 3/2)).

This constant is the best possible for every `m`. With `r = 1/(gamma - 1/2)` it is attained by the potential `(r+1) sech^2(r x)` in one entry of the diagonal and 0 elsewhere.

**All cases of equality:** [*Equality cases in the sharp one-dimensional matrix Lieb--Thirring inequality*](https://github.com/openai/math/tree/main/preprints/Equality-cases-in-the-sharp-one-dimensional-matrix-Lieb-Thirring-inequality-October-5-2026), 5 October 2026. Equality holds if and only if `W` is, in one constant unitary basis and almost everywhere, a diagonal matrix whose entries are 0 or of the
form `(r+1) a^2 sech^2(r a (x - x_0))` with `a > 0` and `x_0` real, both depending on the entry.

**The scalar case came first:** [*Sharp one-dimensional Lieb--Thirring constants*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-One-Dimensional-Lieb-Thirring-Constants-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1, is the case `m = 1`. OpenAI's list names a Lean proof of it ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/262.md), statement file `LiebThirring.lean`), which we did not run.
According to that paper the case `gamma = 1`, `m = 1` was known before (Read and Schulz), and so was the scalar constant at the two ends, `gamma = 1/2` (Hundertmark, Lieb and Thomas) and `gamma = 3/2` (Gardner, Greene, Kruskal and Miura; Lieb and Thirring).

**What it does not say.** It is about dimension one only.

Source: OpenAI, *Sharp one-dimensional Lieb-Thirring inequalities for matrix potentials*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Sharp-one-dimensional-Lieb-Thirring-inequalities-for-matrix-potentials-October-5-2026
