---
rg: 2
id: xy-correlation-length-essential-singularity
kind: claim
title: "In the planar XY model the logarithm of the correlation length grows like a constant over the square root of b_c - b as the inverse temperature b increases to its critical value b_c (OpenAI)"
---

**ESTABLISHED (literature import)** by `xy-correlation-length-essential-singularity-citation`. The result is OpenAI's, not ours.

The XY model with inverse temperature `b > 0` on the box `{-R, ..., R}^2` puts an angle `theta_v` at each point `v`, with density proportional to the exponential of `b` times the sum of `cos(theta_u - theta_v)` over all pairs of neighbours in the box. Let `C_b(r)` be the limit for `R` to infinity of the mean of `cos(theta_0 - theta_(r,0))`, let `m(b)` be the limit of `-(1/r) log C_b(r)` for `r` to infinity,
and let `b_c` be the infimum of all `b > 0` with `m(b) = 0`. It is known that `0 < b_c < infinity` and that `0 < m(b) < infinity` for `0 < b < b_c`. The correlation length is `xi(b) = 1/m(b)`.

**Theorem.** There is a constant `A` with `0 < A < infinity` such that `sqrt(b_c - b) log xi(b)` tends to `A` as `b` increases to `b_c`.

**What it does not say.** The value of `A` is not computed. The theorem is about the square lattice with the cosine interaction of neighbours.

Source: OpenAI, *Essential Singularity of the Correlation Length in the Planar XY Model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Essential-Singularity-of-the-Correlation-Length-in-the-Planar-XY-Model-October-5-2026
