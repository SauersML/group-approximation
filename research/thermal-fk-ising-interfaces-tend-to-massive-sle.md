---
rg: 2
id: thermal-fk-ising-interfaces-tend-to-massive-sle
kind: claim
title: "In a bounded simply connected domain near-critical FK-Ising interfaces with mass m != 0, on isoradial lattices with uniformly bounded angles, converge in law to one random curve that depends only on the domain, its marked points and m; for m > 0 it is driven by sqrt(16/3) times a Brownian motion plus an explicit drift (OpenAI)"
distinct_from:
  random-cluster-interfaces-converge-to-sle: "That page is about the critical point, on the square lattice. This one is about cluster weight 2 at a distance from the critical point that shrinks like the mesh."
---

**ESTABLISHED (literature import)** by `thermal-fk-ising-interfaces-tend-to-massive-sle-citation`. The result is OpenAI's, not ours.

**Domains.** Let `O` be a bounded simply connected plane domain with an interior point `z`, two different boundary points (prime ends) `a, b`, and let `m` be a real number, not 0. For mesh `e > 0` let `O_e` be a finite simply connected polygonal domain made of rhombi of an isoradial lattice whose faces have circumradius `e`, with marked points `a_e, b_e`. The half-angles `t_x` of the rhombi at the primal vertices lie in `[c, pi/2 - c]` with one `c > 0` for all `e`. Let `X_e` and `X` be the conformal maps of `O_e` and `O` onto the unit disc that send `z` to 0 with positive derivative. Suppose that `O_e` tends to `O` in the sense of kernel convergence from `z`, and that `X_e(a_e)` and `X_e(b_e)` tend to `X(a)` and `X(b)`.

**The model.** Choose `r_e` in `(0, 1)` with `r_e/e` tending to `|m|/2`. For `0 < k < 1` let `U_k(t)` be the integral of `(1 - k^2 sin^2 s)^(-1/2)` over `[0, t]` and `K(k) = U_k(pi/2)`; let `k` belong to `r_e` by `r_e = exp(-pi K(sqrt(1 - k^2))/K(k))`. Let `A(t)` in `(0, pi/2)` be given by `U_k(A(t)) = 2 K(k) t/pi`. Put `u_x = A(t_x)` if `m > 0`, and `u_x = pi/2 - A(pi/2 - t_x)` if `m < 0`. The counterclockwise boundary arc from `b_e` to `a_e` is wired by open edges, the arc from `a_e` to `b_e` by open dual edges. A set `E` of open edges inside has probability proportional to

    sqrt(2)^(number of closed loops)  x  product over x in E of sin(u_x/2)  x  product over x not in E of sin(pi/4 - u_x/2),

where the loops are the smoothed boundaries of clusters. One boundary is not closed: the interface `c_e` from `a_e` to `b_e`.

**Theorem.** There is a law `M(O, a, b, m)` on curves from `a` to `b` in the prime end compactification such that for all such sequences with `e` tending to 0 the curves `X_e(c_e)` converge in law to the image under `X` of a curve with law `M(O, a, b, m)`, uniformly up to reparametrization. The law does not depend on the lattices, on the approximating domains or on `r_e`. For `m < 0` it is the law `M(O, b, a, |m|)` run backwards, with primal and dual boundary exchanged.

**The law for m > 0.** Let `p` map `O` conformally onto the upper half-plane with `p(a) = 0` and `p(b) = infinity`. The law `M(O, a, b, m)` is the unique law of a curve whose image under `p` is, for all times, the trace of the Loewner chain `d/dt g_t(v) = 2/(g_t(v) - W_t)`, with `W` a weak solution of

    dW_t = sqrt(16/3) dB_t + (2 pi/3) C_t dt,    W_0 = 0,
    C_t = (4/pi) integral over the half-plane of Im(-1/v) m |q_t'(v)| |grad(h_t o q_t)(v)| dA(v),

such that `C_t` is finite for almost all `t` and the integral of `C_t^2` over `[0, T]` is finite for all `T`, almost surely. Here `q_t(v) = p^(-1)(g_t^(-1)(W_t + v))`, and `h_t` is the bounded solution of `Laplace h = -4m |grad h|` in the part of `O` that is left at time `t`, with value 1 on the primal wired side (the negative half-line for `v`) and 0 on the other side.

**What it does not say.** The equation for `W`, with the conditions above, determines the law. The paper does not claim that solutions are pathwise unique.

Source: OpenAI, *Thermal FK-Ising interfaces and massive SLE*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Thermal-FK-Ising-interfaces-and-massive-SLE-October-5-2026
