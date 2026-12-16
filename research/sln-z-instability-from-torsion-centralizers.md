---
rg: 2
id: sln-z-instability-from-torsion-centralizers
kind: route
title: For each n at least 4 a finite-order matrix in SL_n(Z) has a centralizer with nonzero rational H^2
target: sln-z-not-matricially-stable-for-n-at-least-4
requires:
  - qd-gamma-weak-stability-kills-centralizer-h-even
  - sl4z-involution-centralizers-have-rational-h2
---
`G = SL_n(Z)` is residually finite, by congruence quotients, hence quasidiagonal. It is linear, so it has a gamma-element
(Guentner-Higson-Weinberger with Tu; also Kasparov, as a discrete subgroup of a Lie group). By
`qd-gamma-weak-stability-kills-centralizer-h-even`, hypothesis (U), it is enough to find a finite-order `g ∈ G` with
`H^2(Z_G(g); Q) ≠ 0`.

**n = 4.** `g = [[0, I], [I, 0]]`, by `sl4z-involution-centralizers-have-rational-h2`.

**n ≥ 6.** Let `ζ = e^(2πi/7)`. Let `g` be multiplication by `ζ` on `Z[ζ] ≅ Z^6`, plus the identity on `Z^(n−6)`.
- `det g` is the norm of `ζ`, which is `1`. The order of `g` is 7.
- `g` has no eigenvalue 1 on the first summand, so a matrix commuting with `g` preserves both summands. On `Z[ζ]` it
  commutes with multiplication by `Z[ζ]`, so it is multiplication by an element of `Z[ζ]`. So the centralizer in
  `GL_n(Z)` is `Z[ζ]^× × GL_(n−6)(Z)`.
- `Q(ζ)` is totally complex, so units have norm `1`, and `Z_G(g) = Z[ζ]^× × SL_(n−6)(Z)`, with trivial second factor for
  `n = 6`.
- By Dirichlet, `Z[ζ]^×` has rank `3 − 1 = 2`, so it is `Z/14 × Z^2`. Hence `Z_G(g)` retracts onto `Z^2`, and
  `H^2(Z_G(g); Q)` contains `H^2(Z^2; Q) = Q`.

**n = 5.** Let `λ : Z[i]^2 -> F_2`, `λ(x, y) = y mod (1+i)`, and `N = {(v, m) ∈ Z[i]^2 ⊕ Z : λ(v) = m mod 2} ≅ Z^5`. Let `g` act
on `N` by `(v, m) ↦ (iv, m)`.
- `g` preserves `N`, since `λ(iv) = λ(v)`. It has order 4, and `det g` is the norm of `i^2`, which is `1`.
- *Centralizer.* A matrix commuting with `g` preserves the two rational summands `Q(i)^2` and `Q`. So it is `(X, ε)` with
  `X` linear over `Q(i)` and `ε ∈ Q^×`.
  - It preserves `N ∩ Q = 2Z`, so `ε = ±1`. It preserves the projection of `N` to `Q(i)^2`, which is `Z[i]^2`, so
    `X ∈ GL_2(Z[i])`. It preserves `N ∩ Q(i)^2 = ker λ`, so `λ ∘ X = λ`.
  - Conversely every such `(X, ε)` preserves `N`. The determinant is `N(det X)·ε = ε`, so `ε = 1` in `SL_5(Z)`.
  - So `Z_G(g) ≅ Γ = {X ∈ GL_2(Z[i]) : X_21 ∈ (1+i)}`.
- *Two cusps.* `GL_2(Z[i])` is transitive on `P^1(Q(i))`, since `Z[i]` is principal, with an upper triangular stabilizer
  `B` of `∞`. It is transitive on `P^1(F_2)`, and `Γ` is the stabilizer of a point there. So the `Γ`-orbits on
  `P^1(Q(i))`, which are the cusps of `Γ`, correspond to the `B`-orbits on `P^1(F_2)`. The image of `B` in `GL_2(F_2)` is the group of order 2 generated
  by `[[1,1],[0,1]]`, which has two orbits on the three points.
- *Cohomology.* `Γ` acts on hyperbolic 3-space through `PGL_2(C)`, preserving orientation, with finite kernel. Let
  `Γ' ⊲ Γ` be a torsion-free normal subgroup of finite index. Let `X` be the compact 3-manifold with nonempty torus
  boundary obtained from `H^3/Γ'` by cutting off a `Γ/Γ'`-invariant family of cusp neighbourhoods.
  - `Q' = Γ/Γ'` acts on `X`, and `H^2(Γ; Q) = H^2(X; Q)^(Q')`.
  - `H^2(X) -> H^2(∂X) -> H^3(X, ∂X) = Q -> H^3(X) = 0` is exact, and stays exact on `Q'`-invariants.
  - Each stabilizer of a boundary torus preserves its orientation, since it preserves the orientation of `X` and the
    outward direction. So `H^2(∂X; Q)^(Q')` has one dimension for each `Γ`-orbit of cusps, which is 2.
  - Hence `dim H^2(Γ; Q) ≥ 2 − 1 = 1`. ∎
