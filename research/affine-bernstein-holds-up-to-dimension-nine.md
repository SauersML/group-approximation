---
rg: 2
id: affine-bernstein-holds-up-to-dimension-nine
kind: claim
title: "A smooth entire graph with positive definite Hessian that is affine maximal is a paraboloid in dimensions 3 to 9, but not always in dimension 10 (OpenAI)"
---

**ESTABLISHED (literature import)** by `affine-bernstein-holds-up-to-dimension-nine-citation`. The result is OpenAI's, not ours.

For a smooth function `u` with positive definite Hessian on an open convex set in `R^n` the affine maximal equation is

    sum over i, j of  U^(ij) w_(ij)  =  0,      U = det(D^2 u) (D^2 u)^(-1),      w = (det D^2 u)^(-(n+1)/(n+2)).

It is the Euler equation of the affine area, the integral of `(det D^2 u)^(1/(n+2))`.

**Theorem.** Let `3 <= n <= 9` and let `u` be a solution on a nonempty open convex set whose graph is complete in the metric induced from `R^(n+1)`. Then the set is all of `R^n` and `u(x) = (1/2) x^T A x + b . x + c` with `A` positive definite. This includes all solutions on the whole of `R^n`.

**Dimension ten:** [*A Smooth Nonquadratic Entire Affine Maximal Graph in Dimension Ten*](https://github.com/openai/math/tree/main/preprints/Smooth-Nonquadratic-Affine-Maximal-Graph-in-Dimension-Ten-October-5-2026), 5 October 2026. There is a smooth function on `R^10` with positive definite Hessian at every point that solves the equation with `n = 10` and is not a quadratic polynomial.

**What it does not say.** Nothing is said here about dimensions above ten. For the example in dimension ten completeness of the affine metric is not claimed.

Source: OpenAI, *The affine Bernstein theorem in dimensions three through nine*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/The-affine-Bernstein-theorem-in-dimensions-three-through-nine-September-24-2026
