---
rg: 2
id: critical-xy-correlation-has-a-log-correction
kind: claim
title: "At the critical temperature the spin correlation of the planar XY model at distance r along a lattice axis is B r^(-1/4) (log r)^(1/8) (1 + o(1)) with a constant B > 0 (OpenAI)"
distinct_from:
  xy-correlation-length-essential-singularity: "That page is about the correlation length when the temperature approaches the critical one. This one is about the correlation at the critical temperature."
---

**ESTABLISHED (literature import)** by `critical-xy-correlation-has-a-log-correction-citation`. The result is OpenAI's, not ours.

Let angles `h_x` on the box `[-R, R]^2` of the square lattice have density proportional to `exp(b sum cos(h_x - h_y))`, the sum over all pairs of neighbours in the box, with free boundary. Put

    C_b(r) = lim as R tends to infinity of the mean of cos(h_0 - h_(r e_1)),        e_1 = (1, 0),
    m(b) = lim as r tends to infinity of -(1/r) log C_b(r),        b_c = inf { b > 0 : m(b) = 0 }.

These limits exist, `0 < b_c < infinity` and `m(b_c) = 0`.

**Theorem.** There is a constant `B` in `(0, infinity)` such that, as the integer `r` tends to infinity,

    C_(b_c)(r)  =  B r^(-1/4) (log r)^(1/8) (1 + o(1)).

**What it does not say.** The value of `B` and a rate for the error term are not given. The theorem is stated for distances along a lattice axis.

Source: OpenAI, *The critical logarithmic correction for the planar XY model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-critical-logarithmic-correction-for-the-planar-XY-model-October-5-2026
