---
rg: 2
id: stw28-gamma-from-fu-and-real-rank-zero
kind: route
title: "Divisibility gives real rank zero of the tracial ultrapower, and this gives uniform property Gamma"
target: stw99-problem-xxviii-tracial-divisibility-gamma
requires:
  - tracial-divisibility-gives-tracial-real-rank-zero
  - stw99-problem-xxi-tracial-rr0-implies-gamma
---

Let `A` be unital, simple, separable, nuclear, non-elementary and stably finite, with Winter's tracial divisibility property.
Then `A` has a tracial state, and it is exact. By `tracial-divisibility-gives-tracial-real-rank-zero` the algebra `ℓ^∞(A)/J` has real rank zero.

Fix a free ultrafilter `ω`. Let `J_ω` be the ideal of the bounded sequences with `sup_τ τ(a_i^* a_i) → 0` along `ω`. It contains
`J`. So `ℓ^∞(A)/J_ω` is a quotient of `ℓ^∞(A)/J`, and real rank zero passes to quotients. By the density theorem of Kaplansky every
element of the unit ball of the uniform tracial completion is a limit, in the uniform 2-norm, of elements of the unit ball of
`A`. Hence `ℓ^∞(A)/J_ω` is the ultrapower of the uniform tracial completion, which appears in
`stw99-problem-xxi-tracial-rr0-implies-gamma`. That theorem gives uniform property `Γ`.

**Credit.** Both steps are by others: Fu for the first, OpenAI for the second. We have not seen the combination written down.
