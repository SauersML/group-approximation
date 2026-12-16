---
rg: 2
id: profinite-group-with-abelian-centralizers-proof
kind: route
title: "In characteristic 2 the only scalar matrix of determinant 1 is the identity"
target: profinite-group-with-abelian-centralizers
requires: []
---
This is the proof of Codex gpt-6-astra, M. Kinyon and J. Urban ([version 4](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.35), in our words. We have `ω² + ω + 1 = 0`, and signs do not matter, since the characteristic is 2.

**`G` is infinite.** Let `z = ω + t`, `P_0 = 0`, `P_1 = 1` and `P_(n+1) = zP_n + P_(n-1)`. By induction

`Y^n = [[P_(n-1), P_n], [P_n, P_(n+1)]]` for `n ≥ 1`.

As a polynomial in `t`, `P_(n+1)` has degree `n` and leading coefficient 1. So for `n ≥ 1` the lower right entry of `Y^n` is not 1, and `Y^n ≠ 1`.

**`G` maps onto `SL_2(F_4)`.** Put `t = 0`. This gives a continuous homomorphism to `SL_2(F_4)`. Let `x = [[1, 1], [0, 1]]` and `y = [[0, 1], [1, ω]]` be the images of `X` and `Y`. Write `U(a) = [[1, a], [0, 1]]` and `L(a) = [[1, 0], [a, 1]]`. One computes

`y x y^-1 = L(1)` and `d = y^-1 x y^-2 = [[ω, 0], [0, ω²]]`.

We have `d U(a) d^-1 = U(ω²a)` and `d L(a) d^-1 = L(ωa)`. So the image contains `U(1), U(ω²)` and `L(1), L(ω)`, hence all `U(a)` and `L(a)` with `a ∈ F_4`. By row operations these generate `SL_2(F_4)`. This group has 60 elements and is isomorphic to `Alt(5)`.

**Centralizers are abelian.** Let `K = F_4((t))` be the field of fractions of `R`, and let `1 ≠ g ∈ G`. If `g` were a scalar matrix `λ`, then `λ² = det g = 1`, so `(λ - 1)² = 0` and `g = 1`. So `g` is not a scalar matrix. Then there is a vector `v ∈ K²` such that `v` and `gv` are a basis. A matrix `m` that commutes with `g` is determined by `mv`, because `m(gv) = g(mv)`. If `mv = αv + βgv`, then `m` and `α + βg` agree on `v`, so `m = α + βg`. So all matrices that commute with `g` lie in the commutative ring `K[g]`, and the centralizer of `g` in `G` is abelian. ∎
