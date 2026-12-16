---
rg: 2
id: zero-temperature-parisi-measure-has-full-support
kind: claim
title: "Every minimizer of the zero-temperature Parisi functional of the Sherrington-Kirkpatrick model without external field has full support [0, 1) (OpenAI)"
---

**ESTABLISHED (literature import)** by `zero-temperature-parisi-measure-has-full-support-citation`. The result is OpenAI's, not ours.

**The functional.** Let `U` be the set of nonnegative, nondecreasing, right-continuous integrable functions `g` on `[0, 1)`, and let `mu_g` be the measure on `[0, 1)` with `mu_g([0, t]) = g(t)`. For `g` in `U` let

    Phi_g(t, x)  =  sup over a of the mean of   | x + B_1 - B_t + integral over [t, 1] of g(s) a_s ds |  -  (1/2) integral over [t, 1] of g(s) a_s^2 ds,

where `B` is Brownian motion and `a` runs over the progressively measurable processes with values in `[-1, 1]` adapted to the increments of `B` after time `t`. It solves `Phi_t = -(1/2)(Phi_xx + g(t) Phi_x^2)` with `Phi(1, x) = |x|`. Put

    P(g)  =  Phi_g(0, 0)  -  (1/2) integral over [0, 1] of t g(t) dt.

The minimum of `P` over `U` is the limit of `(1/n) E max H_n(s)` over `s` in `{-1, 1}^n`, where `H_n(s) = n^(-1/2) sum over i < j of J_ij s_i s_j` with independent standard Gaussian `J_ij` (A. Auffinger and W.-K. Chen).

**Theorem.** If `g` in `U` minimizes `P`, then the support of `mu_g` in `[0, 1)` is all of `[0, 1)`. In particular `g(a) < g(b)` for `0 <= a < b < 1`. Moreover, let `X` solve `dX_t = g(t) u(t, X_t) dt + dB_t`, `X_0 = 0`, where `u` is the `x`-derivative of `Phi_g`, and let `u_x` be the second `x`-derivative of `Phi_g`. Then for `0 <= t < 1`

    E[u(t, X_t)^2] = t        and        E[u_x(t, X_t)^2] = 1.

**Also proved elsewhere.** The paper says that Chen (2026, Theorem 1.3) proves the same statement on the support, together with smoothness of the measure.

**What it does not say.** The theorem has no external field and only the covariance `t^2/2`; the paper claims no extension to a field or to mixed models.

Source: OpenAI, *Full support of the zero-temperature Sherrington-Kirkpatrick order parameter*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Full-support-of-the-zero-temperature-Sherrington-Kirkpatrick-order-parameter-September-27-2026
