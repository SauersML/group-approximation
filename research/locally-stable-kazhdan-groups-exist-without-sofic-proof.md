---
rg: 2
id: locally-stable-kazhdan-groups-exist-without-sofic-proof
kind: route
title: In an infinite simple group that is not hyperlinear every almost representation is asymptotically trivial
target: locally-stable-kazhdan-groups-exist-without-sofic
requires:
  - binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear
  - infinite-simple-group-permutation-stable-iff-nonsofic
---
**Structure.** `H` is infinite, finitely presented, simple, has property (T) and is not hyperlinear, by the first prerequisite. Sofic groups are hyperlinear, so `H` is not sofic.

**Item 1.** This is the second prerequisite. A stable group is locally stable, because homomorphisms are partial homomorphisms.

**Item 2.** Let `‖x‖ = tr(x*x)^{1/2}` with the normalized trace `tr` on `M_k(C)`. Let `φ_n : H -> U(k_n)` satisfy `‖φ_n(gh) − φ_n(g)φ_n(h)‖ -> 0` for all `g, h`. We show `‖φ_n(g) − 1‖ -> 0` for every `g`. Then the trivial homomorphisms correct `φ_n`. Applied to a constant sequence this also shows that every homomorphism `H -> U(k)` is trivial.

Suppose that this fails for some `g_0`. Pass to a subsequence along which `‖φ_n(g_0) − 1‖ >= c > 0`, fix a nonprincipal ultrafilter `ω`, and let `φ : H -> U(M)` be the induced homomorphism into the unitary group of the tracial ultraproduct `M` of the
`M_{k_n}(C)`, with trace `τ`. Then `φ(g_0) ≠ 1`.

- Let `K = {g ∈ H : φ(g) is a scalar}`. This is a normal subgroup of `H`. If `K = H`, then `φ` is a homomorphism to an abelian group. `H` is infinite and simple, and it is not abelian since abelian simple groups are finite. So `H` is perfect and `φ` is
  trivial, against `φ(g_0) ≠ 1`. Hence `K = 1`.
- For `g ≠ 1` the unitary `φ(g)` is not a scalar, so `|τ(φ(g))| < 1` by the equality case of the Cauchy-Schwarz inequality for the faithful trace `τ`.
- Let `ψ_n = φ_n ⊗ \bar{φ_n}` and take tensor powers `ψ_n^{⊗m}`, which map `H` to `U(k_n^{2m})`. For fixed `m` they are again almost homomorphisms, because `‖u ⊗ v − u' ⊗ v'‖ <= ‖u − u'‖ + ‖v − v'‖` for unitaries. The limit of
  `tr ψ_n^{⊗m}(g)` along `ω` is `|τ(φ(g))|^{2m}`, which tends to `0` as `m -> ∞` for every `g ≠ 1`.
- So for each finite `F ⊆ H` and `ε > 0`, choosing first `m` with `|τ(φ(g))|^{2m} < ε/2` for `g ∈ F \ {1}` and then `n` in a suitable set of `ω`, there is a map `ψ : H -> U(k)` that is multiplicative on `F` up to `ε` and has `|tr ψ(g)| < ε` for `g ∈ F \ {1}`. This is hyperlinearity of `H`, a contradiction. ∎

**Search, 2026-12-15.** Read: Bradford, arXiv:2211.15249v2, Section 6; Fournier-Facio, Gerasimova and Spaas, arXiv:2307.13155, introduction and Section 6; Fournier-Facio, arXiv:2512.09180, pages 1 to 3, where the principle used here is stated. The dichotomy "simple and nonsofic implies stable" was already noted in this graph in September; it is a routine argument.
