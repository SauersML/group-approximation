---
rg: 2
id: heisenberg-magnetization-is-uniform-on-a-sphere
kind: claim
title: "In the nearest-neighbour quantum Heisenberg ferromagnet without field on three-dimensional tori of even side, at low enough temperature, the exponential moments of the magnetization per site tend to those of a uniformly distributed vector of fixed length m > 0 (OpenAI)"
distinct_from:
  quantum-heisenberg-ferromagnet-magnetizes: "That page is about the existence of magnetized equilibrium states. This one is about the law of the magnetization in the symmetric state without field."
  bloch-law-for-the-quantum-heisenberg-ferromagnet: "That page is about the size of the magnetization at low temperature. This one is about its direction and length at one fixed low temperature."
---

**ESTABLISHED (literature import)** by `heisenberg-magnetization-is-uniform-on-a-sphere-citation`. The result is OpenAI's, not ours.

**The model.** Let `S` be one of `1/2, 1, 3/2, ...`, and let `S^1, S^2, S^3` be the irreducible spin matrices of size `2S + 1`, with `[S^1, S^2] = i S^3` and cyclically, and with sum of squares `S(S+1)`. For even `L >= 4` let the torus `(Z/L)^3` have `V = L^3` sites, and on the tensor product of the spaces of all sites let

    H = - sum over nearest neighbours {x, y} of (S_x^1 S_y^1 + S_x^2 S_y^2 + S_x^3 S_y^3),        M^a = sum over x of S_x^a.

Let `<A>` be the trace of `A exp(-b H)` divided by the trace of `exp(-b H)`. For `h >= 0` let `p(h)` be the limit, over even `L` tending to infinity, of `(1/(b V)) log Tr exp(-b (H - h M^3))`, and let `m` be the right derivative of `p` at 0.

**Theorem.** For every `S` there is a finite `b_0(S)` such that for every fixed `b >= b_0(S)` one has `m > 0` and, over even `L` tending to infinity, for all `t` in `R^3`

    < exp( (1/V)(t_1 M^1 + t_2 M^2 + t_3 M^3) ) >   tends to   sinh(m|t|)/(m|t|)      (1 for t = 0),

which is the mean of `exp(m t.n)` over a uniformly distributed unit vector `n`. Moreover `V^(-2)` times the sum of `<S_x . S_y>` over all ordered pairs `(x, y)` of sites, `x = y` included, tends to `m^2`.

**What it does not say.** The theorem gives no value for `b_0(S)`. It is for the nearest-neighbour model in dimension three.

Source: OpenAI, *The spherical magnetization law for the three-dimensional quantum Heisenberg ferromagnet*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-spherical-magnetization-law-for-the-three-dimensional-quantum-Heisenberg-ferromagnet-October-5-2026
