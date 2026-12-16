---
rg: 2
id: critical-xy-spin-field-is-imaginary-chaos
kind: claim
title: "The critical planar XY spin field in a square with boundary angles 0, normalized by the magnetization a_n at the centre and an explicit Green function factor, converges to an imaginary Gaussian chaos; a_n is A n^(-1/8) (log n)^(1/16) (1 + o(1)) (OpenAI)"
distinct_from:
  critical-xy-correlation-has-a-log-correction: "That page is about the correlation of two spins in infinite volume. This one is about the whole spin field in a square with fixed boundary."
---

**ESTABLISHED (literature import)** by `critical-xy-spin-field-is-imaginary-chaos-citation`. The result is OpenAI's, not ours.

**The critical point.** In the planar XY model with free boundary, angles `t_x` on a box of `Z^2` have density proportional to `exp(b sum of cos(t_x - t_y))`, the sum over edges. Let `C_b(r)` be the infinite-volume limit of the mean of `cos(t_0 - t_(r,0))`, let `m(b)` be the limit of `-(1/r) log C_b(r)`, and let `b_c` be the infimum of all `b > 0` with `m(b) = 0`.

**The field.** Let `D = (-1, 1)^2`, let `D_n` be the points of `n^(-1) Z^2` in the closed square, and take the model on `D_n` at `b = b_c` with `t_x = 0` at all points on the boundary of the square. Let `a_n > 0` be the mean of `cos(t_0)`, `K = 2/pi`, and let `G_n` be the inverse of the operator that sends `u`, zero on the boundary, to the sum over neighbours `y` of `u(x) - u(y)`. Put

    S_n = n^(-2) sum over x in D_n inside D of  a_n^(-1) exp((G_n(x,x) - G_n(0,0))/(2K)) e^(i t_x) (point mass at x).

**The limit.** Let `P` be the Gaussian free field on `D`, zero on the boundary, with covariance `G` the inverse of minus the Laplacian, let `P_e` be its averages on circles of radius `e`, and let `V` be the limit of `exp(i P_e/sqrt(K) + E[P_e^2]/(2K))` as `e` tends to 0. Then `V` has mean 1 and `E[V(z) V(w)^*] = exp(G(z,w)/K)`, which is of order `|z - w|^(-1/4)`.

**Theorem.** As `n` tends to infinity, `S_n` converges in law to `V` in `H^(-3)_loc(D)`. For smooth functions `f_1, ..., f_k` with compact support in `D` the laws of `(S_n(f_1), ..., S_n(f_k))` and all their mixed moments, with complex conjugates, converge to those of `V`.

**The normalization.** [*Critical Center Magnetization in the Planar XY Model*](https://github.com/openai/math/tree/main/preprints/Critical-Center-Magnetization-in-the-Planar-XY-Model-October-5-2026), 5 October 2026, using theorems of the first paper and of two others: there is a constant `A` in `(0, infinity)` with

    a_n = A n^(-1/8) (log n)^(1/16) (1 + o(1)).

**What it does not say.** The value of `A` is not given. The limit is proved for this square with all boundary angles 0; the first paper does not carry it over to infinite volume with free boundary.

Source: OpenAI, *The Critical Spin Field of the Planar XY Model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-Critical-Spin-Field-of-the-Planar-XY-Model-October-5-2026
