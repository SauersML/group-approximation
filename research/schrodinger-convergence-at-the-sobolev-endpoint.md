---
rg: 2
id: schrodinger-convergence-at-the-sobolev-endpoint
kind: claim
title: "For n >= 2 and f in H^s(R^n) with s = n/(2(n+1)), the free Schrodinger evolution of f converges to f almost everywhere as t -> 0 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Endpoint convergence for the planar Schrodinger equation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Endpoint-convergence-for-the-planar-Schrodinger-equation-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `n >= 2` and `s = n/(2(n+1))`, so `s = 1/3` in the plane. For `f` in the Sobolev space `H^s(R^n)` and `a > 0` let `U_a f(x, t)` be the inverse Fourier transform of `exp(-(a + it)|ξ|^2) f^(ξ)`. There is a set `E` in `R^n` with complement of measure zero such that for every `x` in `E`:

- the limit `u(x, t)` of `U_a f(x, t)` as `a -> 0` exists for every real `t` with `0 < t < 1`, uniformly in `t`;
- `u(x, t)` tends to `f(x)` as `t -> 0`, where `f(x)` is the limit of the means of `f` over small balls about `x`.

The case `n = 2` is the first paper. The case `n >= 3` is OpenAI, [*Endpoint pointwise convergence for the Schrodinger equation in higher dimensions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Endpoint-pointwise-convergence-for-the-Schrodinger-equation-in-higher-dimensions-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The question it answers.** Carleson's question how smooth `f` must be for convergence almost everywhere, in the case of equality. In dimension one the answer is `s >= 1/4` (Carleson; Dahlberg and Kenig). For `n >= 2` Bourgain proved that `s >= n/(2(n+1))` is necessary, and convergence for every larger `s` is due to Du, Guth and Li (`n = 2`) and to Du and Zhang (`n >= 3`).

**What it gives us.** No page of ours uses these theorems yet.

**What it leaves open.** The estimate of the maximal function in `L^3` on balls at the endpoint in the plane: the first paper says that it does not assert it.
