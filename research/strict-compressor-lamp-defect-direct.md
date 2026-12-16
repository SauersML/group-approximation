---
rg: 2
id: strict-compressor-lamp-defect-direct
kind: route
title: "The lamp at a compressed coset does not commute with the subgroup, by one computation in the group"
target: kun-thom-wreath-factor-is-exact-nonnormalized-commutant
requires: []
---

This route computes in the group. About models it uses only the standard fact that the canonical trace of a countable hyperlinear group comes from a tracial ultraproduct of matrix algebras. It does not use `kazhdan-commutants-are-internal`. Notation of the target: `Γ < G` is infranormal and not normal, `X = G/Γ`, `W = (⊕_X C_2) ⋊ G`, `N = L(W)`, `σ(g) = λ_W(g)`, and `a_x` is the lamp at `x`.

**A strict compressor.** The elements `t` with `tΓt^(-1) <= Γ` generate `G`. If equality held for all of them, all would normalize `Γ`, and `Γ` would be normal. So there is `t` with `tΓt^(-1)` a proper subgroup of `Γ`. Choose `γ` in `Γ` outside `tΓt^(-1)`.

**The defect.** For `g` in `G`, `σ(g) a_x σ(g)^* = a_(gx)`. So `a_Γ` commutes with `σ(Γ)`. Next `σ(t) a_Γ σ(t)^* = a_(tΓ)` and `σ(γ) a_(tΓ) σ(γ)^* = a_(γtΓ)`. If `γtΓ = tΓ`, then `t^(-1)γt` is in `Γ`, that is, `γ` is in `tΓt^(-1)`, which is excluded. So `a_(tΓ)` does not commute with `σ(γ)`, and `σ(Γ)' ∩ N` is not normalized by `σ(t)`.

**Its size.** For `x ≠ y` the unitary `a_x a_y` is a group element different from 1, so its trace is 0. Hence `|a_x - a_y|^2 = 2 - 2τ(a_x a_y) = 2`. For the projections `q_x = (1 + a_x)/2` the distance is `|a_x - a_y|/2 = 1/√2`.

**The dichotomy.** As usual for hyperlinear groups, let `G`, and so `W`, be countable. Let `W` be hyperlinear. Then there is a trace-preserving embedding `Θ` of `L(W)` in a tracial ultraproduct of matrix algebras. (Let `π` be an injective homomorphism of `W` to the unitary group of such an ultraproduct. The normalized trace of `π(w) ⊕ 1` is `(τ(π(w)) + 1)/2`, which has absolute value less than 1 for every `w ≠ 1`. So the traces of the tensor powers of `π ⊕ 1` tend to 0 at every `w ≠ 1`, and a diagonal sequence gives `Θ`. This is due to Rădulescu.) Then `Θ∘σ` is a trace-faithful representation of `G`. The element `Θ(a_Γ)` commutes with the image of `Γ`, and `Θ(a_(tΓ))` is at distance `√2` from its conjugate by the image of `γ`. So the commutant of the image of `Γ` is not normalized by the image of `G`. The second item of the target is the contrapositive. ∎
