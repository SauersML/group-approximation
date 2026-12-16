---
rg: 2
id: tingley-sphere-isometries-extend-linearly
kind: claim
title: "Every isometry from the unit sphere of a real Banach space onto the unit sphere of another one extends to a linear isometry of the spaces (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A positive solution to Tingley's problem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-positive-solution-to-Tingleys-problem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `X` and `Y` be nonzero real Banach spaces with unit spheres `S_X` and `S_Y`, and let `f : S_X -> S_Y` be a bijection with `||f(x) - f(y)|| = ||x - y||` for all `x, y`. Then `T(0) = 0`, `T(x) = ||x|| f(x/||x||)` is a linear isometry of
`X` onto `Y`, and it is the only linear map that extends `f`. For complex Banach spaces this gives a real-linear map.

**The question it answers.** Tingley's problem. It was known for many classes of spaces, among them all pairs of von Neumann algebras (Fernández-Polo and Peralta) and unital complex C*-algebras against arbitrary real Banach spaces (Mori and Ozawa), and for all two-dimensional
spaces (Banakh). For noncommutative `L^p`-spaces of arbitrary von Neumann algebras it was known when both spaces are of this kind (Huang and Zhu for `1 < p < ∞`, `p ≠ 2`; Mori for preduals, the case `p = 1`).

**What it gives us.** The unit sphere of a Banach space, as a metric space, determines the space with its norm. So a question of the form "what does the unit sphere remember about the group?" is now always a question about linear isometries. For `ℓ^1(G)` the answer is: only the number
of elements of `G`. For the group C*-algebras and the group von Neumann algebras of discrete groups and for their noncommutative `L^p`-spaces the reduction was known before, by the theorems just named. The theorem here covers all these cases at once and asks nothing of the second space.

**What it leaves open.** Nothing in this form. That `f` is onto is needed: the map from `{1, -1}` to the plane with the maximum norm that sends 1 to `(1, 0)` and -1 to `(-1, 1)` is an isometry of unit spheres that is not onto, and no linear map extends it. Complex conjugation shows that the extension need not be complex-linear.
