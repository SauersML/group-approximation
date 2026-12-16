---
rg: 2
id: penrose-inequality-anti-de-sitter-initial-data
kind: claim
title: Penrose inequality with cosmological constant -3 - asymptotically hyperbolic data in dimension three with the dominant energy condition and future timelike mass vector have mass m >= (r + r^3)/2, where 4 pi r^2 is the least area enclosing the weakly future trapped boundary (OpenAI)
---

**ESTABLISHED (literature import)** by `penrose-inequality-anti-de-sitter-initial-data-citation`. The result is OpenAI's, not ours.

Let `b = dr^2/(1+r^2) + r^2 sigma` be the hyperbolic metric in polar coordinates, `sigma` the round metric of the unit sphere. Let `Omega` be a connected orientable 3-manifold with nonempty compact smooth boundary `S`, a Riemannian metric `g`, complete with `S` included, and a symmetric covariant 2-tensor `K`, all smooth up to `S`, with exactly one end, on which
`g - b` lies in `C^(2,alpha)_tau` and `K` in `C^(1,alpha)_tau` for some `0 < alpha < 1` and `3/2 < tau < 3`: the `b`-norms of the derivatives up to order 2 and 1, and the Hölder seminorms, are `O(r^(-tau))`. Put `16 pi mu = R_g + 6 + (tr K)^2 - |K|^2` and `8 pi J = div(K - (tr K) g)`. Assume

- `mu >= |J|`, and the integral of `(1+r^2)^(1/2) (mu + |J| + |K|^2)` is finite,
- `H + tr_S K <= 0` on every component of `S`, with the normal towards the end.

The *mass vector* `(p_0, p_1, p_2, p_3)` consists of the four limits of flux integrals of `g - b` against the functions `(1+r^2)^(1/2)` and `r x_i`, `i = 1, 2, 3`, where the `x_i` are the coordinate functions of the unit sphere, with the factor `1/(16 pi)` (Wang; Chruściel and Herzlich). Assume `p_0 > (p_1^2+p_2^2+p_3^2)^(1/2)` and put
`m = (p_0^2 - p_1^2 - p_2^2 - p_3^2)^(1/2)`. Let `A(S)` be the least area of enclosing cuts, defined as on `spacetime-penrose-inequality-for-enclosing-area`, and `r_A = (A(S)/(4 pi))^(1/2)`.

**Theorem.** `m >= (r_A + r_A^3)/2`. The constant is sharp.

**Theorem** (equality). Let `S` be connected with `H + tr_S K = 0` and with least area among all enclosing cuts, and suppose that no compact smooth embedded two-sided enclosing surface in the interior of `Omega` has `H + tr K <= 0` everywhere. Then equality holds if and only if `(g, K)` is induced by a smooth proper spacelike embedding of `Omega` in the
maximally extended Schwarzschild--anti-de Sitter spacetime of parameter `m`, with the interior in one exterior of the black hole, `S` a full section of its future horizon or the bifurcation sphere, and the end reaching conformal infinity.

**Theorem** (second paper; `K = 0`). Let `R_g >= -6` and `H <= 0` on `S`, with the same decay of `g`, finite limits `p_0, ..., p_3` and `(1+r^2)^(1/2) (R_g + 6)` integrable on the end. Then `p_0 >= (r_A + r_A^3)/2` in every such chart at infinity, without a condition on the other `p_i`.

**Theorem** (third paper; a local statement). Fix a Schwarzschild--anti-de Sitter exterior of positive mass, a trace-free and divergence-free tensor `q` with decay as for `K`, and a branch of decaying positive solutions of the conformal constraint equation for `epsilon q`, with the boundary condition that makes `H + tr_S K = 0` on `S`, that starts at this exterior and has finite and future timelike mass vector. Then for all small `epsilon`, depending on these
choices, the bound holds with the area of `S` itself in place of `A(S)`; for small `epsilon > 0` equality holds exactly when `q` is invariant under all rotations.

**What it does not say.** The numbers `p_1, p_2, p_3` belong to the mass of the metric; they are not the ADM momentum. The mass belongs to the given slice, and nothing is claimed when the slice is changed. No stronger bound with terms for charge or angular momentum is given, higher dimensions are not treated, and equality is not
classified for boundaries outside the class in the second theorem.

Source: OpenAI, *The nonmaximal anti-de Sitter Penrose Inequality and original-data rigidity*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-nonmaximal-anti-de-Sitter-Penrose-Inequality-and-original-data-rigidity-October-5-2026

Source: OpenAI, *The Penrose inequality for maximal asymptotically hyperbolic initial data*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-Penrose-inequality-for-maximal-asymptotically-hyperbolic-initial-data-October-5-2026

Source: OpenAI, *A local Penrose inequality for conformal perturbations of Schwarzschild–anti-de Sitter data*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-local-Penrose-inequality-for-conformal-perturbations-of-Schwarzschild-anti-de-Sitter-data-October-5-2026
