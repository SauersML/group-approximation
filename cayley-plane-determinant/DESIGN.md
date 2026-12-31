# Design

`H = ∫ w wᵀ`, `Ĥ = ∫ P(w)`, `P(w)` the projection onto the Cayley line of `w`.

Lemmas in order.

1. Octonions as pairs of quaternions: `(x n) n* = |n|² x`, `a (a* b) = |a|² b`, `|xy| = |x||y|`,
   `⟨d m, z⟩ = ⟨d, z m*⟩`, `(xy)* = y* x*`. Each is a polynomial identity in real coordinates.
2. For `|u| = 1`, `u = (a, b)`: `P(u) x = (|a|² x₁ + x₂ (b* a), x₁ (a* b) + |b|² x₂) =: Q(u,u) x`.
   `Q` is bilinear in `u`, so `P(u) = L(u uᵀ)` with `L A = Σ Q(eᵢ, A eᵢ)`.
3. `T A = (L A - A)/7`: `T(u uᵀ) ≥ 0` (as `u` lies on its Cayley line), `T 1 = 1` (`L 1 = 8`),
   `tr T(u uᵀ) = 1` (`tr Q(u,u) = 8`).
4. `det H ≤ det (T H)`: diagonalize `H = Σ λᵢ eᵢeᵢᵀ` and `T H` (basis `fⱼ`, eigenvalues `μⱼ`).
   `Mᵢⱼ = ⟨fⱼ, T(eᵢeᵢᵀ) fⱼ⟩` is doubly stochastic and `μⱼ = Σ Mᵢⱼ λᵢ`. Use AM-GM.
5. `Ĥ = L H`, so `(Ĥ - H)/7 = T H`.

No Spin(9) involutions are needed.
