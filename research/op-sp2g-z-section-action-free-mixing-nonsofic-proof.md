---
rg: 2
id: op-sp2g-z-section-action-free-mixing-nonsofic-proof
kind: route
title: The extension is nonsofic by Thom's preprint, so its section action is nonsofic, and that action is mixing because it comes from a factor of a Bernoulli shift of the extension
target: op-sp2g-z-section-action-free-mixing-nonsofic
requires: [op-finite-extension-sofic-iff-section-action-sofic, thom-deligne-extensions-nonsofic-in-genus-at-least-5]
---

**The input.** `W = E_g / mC` is nonsofic for `g >= 5` and `m >= 3`: item 2 of
`thom-deligne-extensions-nonsofic-in-genus-at-least-5`, which imports it from Thom,
https://arxiv.org/abs/2612.24298 (not refereed), Remark after Corollary C. `W` is countably infinite, and `N = C / mC` is a central subgroup of order `m >= 3`.

**Free.** `Ω/N` is a free `Q`-action that lifts to `Ω`, by item 1 of `op-finite-extension-sofic-iff-section-action-sofic`.

**Mixing.**
- For almost every `x ∈ [0,1]^W`, let `s_x(q)` be the point of the coset `π^(-1)(q)` at which `x` is largest. With
  `(w.x)(v) = x(w^(-1)v)`, `s_(w.x)(π(w)q) = w s_x(q)`, so `x ↦ s_x` is `W`-equivariant. The values `s_x(q)` are
  independent and uniform in the cosets, so the image of the measure is the measure of `Ω`.
- So `Ω` is a factor of the Bernoulli shift `[0,1]^W`, which is mixing because `W` is infinite. Hence `W` acts on `Ω` by a
  mixing action.
- Let `A, B ⊆ Ω/N` be measurable, with inverse images `A', B' ⊆ Ω`, and let `q_i -> ∞` in `Q`. Choose `w_i ∈ W` with
  `π(w_i) = q_i`. Then `w_i -> ∞`, and `μ(q_i A ∩ B) = μ(w_i A' ∩ B') -> μ(A')μ(B') = μ(A)μ(B)`.

**Not sofic, in the sense used in the required claim.** That is (a) ⇔ (b) of
`op-finite-extension-sofic-iff-section-action-sofic`, since `W` is not sofic. By (a) ⇔ (c), no free p.m.p. `Q`-action that
lifts to `W` is sofic. `Q` is residually finite, by reduction modulo integers, hence sofic. So by item 2 of the same claim no
such action is weakly contained in a Bernoulli shift of `Q`.

**Not sofic, in the sense of Păunescu.** His definition asks for an embedding of the crossed product
`L^∞(Y) ⋊ Q` into an ultraproduct of matrix algebras `M_(n_k)`, sending `L^∞(Y)` into the ultraproduct of the diagonal
algebras and each `u_q` to an ultraproduct of permutation matrices. As in his paper, embeddings are taken to preserve the trace. For
`Ω/N` this is automatic: the action is free and ergodic, so the crossed product is a II_1 factor and has only one trace.
Conventions: `u_q f u_q^(-1) = f(q^(-1) · )`, and the permutation matrix of `σ` sends `e_v` to `e_(σv)`. For a free action such an embedding gives the finite
models of the required claim:
- lift `u_q` to permutations `σ_k(q)` of `V_k = {1, ..., n_k}`, with `σ_k(1) = id`. Multiplicativity in the ultraproduct says
  that `σ_k(q)σ_k(q')v = σ_k(qq')v` for most `v`. The trace of `u_q` is `0` for `q ≠ 1`, so `σ_k(q)` moves most `v`;
- lift the projections `1_(P = c)` of a finite partition `P` to the indicator functions of a partition `p_k` of `V_k`. The
  trace of a product of the projections `u_q^(-1) 1_(P = c_q) u_q`, over `q` in a finite set, is the measure of
  `{y : P(qy) = c_q for all q}`. So the law of `(p_k(σ_k(q)v))_q` tends to the law of `(P(qy))_q` along the ultrafilter.

So a free action that is sofic in Păunescu's sense is sofic in the sense of the required claim, and neither `Ω/N` nor any
other free `Q`-action that lifts to `W` is sofic in his sense. ∎
