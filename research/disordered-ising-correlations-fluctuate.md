---
rg: 2
id: disordered-ising-correlations-fluctuate
kind: claim
title: "In the planar Ising model with random bonds 1 - eps and 1 + eps at the critical temperature E[C^2]/E[C]^2 for the spin correlation C at distance r is (log r)^(1/4 + o(1)), for small fixed eps, under estimates for the model with equal bonds (OpenAI)"
distinct_from:
  weak-random-bond-ising-interfaces-are-sle: "That page is about the interfaces of the model. This one is about the fluctuation of its spin correlations."
---

**ESTABLISHED (literature import)** by `disordered-ising-correlations-fluctuate-citation`. The result is OpenAI's, not ours.

**The model.** Let `0 < eps < 1`. The edges `xy` of `Z^2` get independent bonds `J_xy`, equal to `1 - eps` or `1 + eps` with probability 1/2 each. For given bonds and inverse temperature `b`, the Ising model on the box `{-n, ..., n}^2` has weights `exp(b sum of J_xy s_x s_y)`, with free boundary or with all spins outside equal to 1. Let `b_c` be the infimum of all `b` for which the mean over the bonds of the limit of `<s_0>` with boundary spins 1 is positive. For an integer `r >= 3` let `C(r)` be the limit, as `n` tends to infinity, of `<s_0 s_(r,0)>` at `b_c` with free boundary, for given bonds, and let

    R(r) = E[C(r)^2] / E[C(r)]^2,

with means over the bonds.

**Assumption.** The estimates for the critical model with equal bonds that the paper takes from OpenAI's *Conformal universality of bulk Ising correlations under weak interactions* (23 September 2026) and lists in its section on the reference measure. They bound the conditional mean of a local function, given the spins on a large square around it, and give the size of this mean for the spin and for the energy.

**Theorem.** Under this assumption there is `eps_0 > 0` such that for every fixed `eps` in `(0, eps_0)`

    log R(r) / log log r   tends to   1/4      as r tends to infinity,

and `b_c` is the unique positive solution `b` of `sinh(2b(1 - eps)) sinh(2b(1 + eps)) = 1`.

**What it does not say.** The theorem gives the exponent of the logarithm only, not `R(r)` up to a factor `1 + o(1)`.

Source: OpenAI, *Logarithmic Relative Fluctuations in the Weakly Disordered Planar Ising Model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Logarithmic-Relative-Fluctuations-in-the-Weakly-Disordered-Planar-Ising-Model-October-5-2026
