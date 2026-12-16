---
rg: 2
id: hyperbolicity-cone-without-semidefinite-lift
kind: claim
title: "Some hyperbolicity cone is not even a projection of the feasible set of a linear matrix inequality (OpenAI)"
distinct_from:
  nonspectrahedral-hyperbolicity-cone-exists: "that one excludes a description by a linear matrix inequality in the same variables, for an explicit cone; here auxiliary variables are allowed as well, and the cone is not explicit."
---

**ESTABLISHED (literature import)** by `hyperbolicity-cone-without-semidefinite-lift-citation`. The result is OpenAI's, not ours.

A real homogeneous polynomial `p` is hyperbolic with respect to `e` if `p(e) > 0` and for every `x` all roots of `t -> p(te - x)` are real. Its closed hyperbolicity cone is the set of `x` for which all these roots
are `>= 0`. A set in `R^d` has a finite semidefinite lift if it is `{x : there is u in R^a with A_0 + sum x_i A_i + sum u_j B_j >= 0}` for finitely many real symmetric matrices of one finite size.

**Theorem.** There is a hyperbolic polynomial whose closed hyperbolicity cone has no finite semidefinite lift.

So the projected Lax conjecture is false, and with it the generalized Lax conjecture.

**What it gives us.**

- By the definition of a lift: this cone is not the projection of the feasible set of any semidefinite program, however many variables are added.
- The explicit cone in 23 variables on the page `nonspectrahedral-hyperbolicity-cone-exists` is not an example: by another paper of OpenAI, [*An exact semidefinite lift of a nonspectrahedral hyperbolicity cone*](https://github.com/openai/math/tree/main/preprints/An-Exact-Semidefinite-Lift-of-a-Nonspectrahedral-Hyperbolicity-Cone-October-5-2026), it has a lift with 307 auxiliary variables.

**What it does not say.** The theorem asserts existence in high dimension; no small or explicit cone is given. If all nonzero boundary points are smooth points of the polynomial, a lift does exist (Netzer and Sanyal).

Source: OpenAI, *Hyperbolicity Cones Without Semidefinite Lifts*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Hyperbolicity-Cones-Without-Semidefinite-Lifts-October-5-2026
