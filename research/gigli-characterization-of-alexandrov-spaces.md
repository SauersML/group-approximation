---
rg: 2
id: gigli-characterization-of-alexandrov-spaces
kind: claim
title: "For n >= 2 a complete separable metric space is n-dimensional Alexandrov with curvature >= kappa exactly when it is an RCD((n-1) kappa, n) space, with n-dimensional Hausdorff measure of full support, whose distributional sectional curvature is >= kappa (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Gigli’s distributional curvature characterization of Alexandrov spaces*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Giglis-distributional-curvature-characterization-of-Alexandrov-spaces-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `n >= 2` be an integer, `κ` a real number and `(M, d)` a complete separable metric space with its `n`-dimensional Hausdorff measure `m`. Then `(M, d)` is an `n`-dimensional Alexandrov space with curvature bounded below by `κ` if and only if `m` has full support, `(M, d, m)` is an `RCD((n-1)κ, n)` space, and `R(X, Y, Y, X)(f) >= κ ∫ f (|X|^2 |Y|^2 - <X, Y>^2) dm` for all test vector
fields `X, Y` and all nonnegative test functions `f`. Here `R` is the distributional curvature of Gigli: the integral expression that the usual formula for the curvature tensor becomes after partial integration, for the test functions and test fields of his calculus.

**The question it answers.** A conjecture of Gigli. That Alexandrov spaces satisfy the RCD condition was known (Petrunin; Zhang and Zhu; with the Sobolev theory of Kuwae, Machigashira and Shioya).

**A step of the proof.** For the direction from the curvature bound to Alexandrov's comparison of triangles, the paper uses a theorem of a companion paper of OpenAI: `weak-hessian-bounds-hold-on-every-rcd-geodesic`.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Other reference measures: the paper stresses that the theorem is for the Hausdorff measure itself.
