---
rg: 2
id: cross-ratios-in-free-groups-are-units-proof
kind: route
title: The vector of a point is the ray to its end in the tree, with coefficients 0, 1 and -1; so quotients are integer series that begin with 1 or -1, and modulo 2 a quadrangle would have its diagonal points on a line
target: cross-ratios-in-free-groups-are-units
requires: []
---

In `R` and `K` the *first term* of a series is its term at the smallest element of the support. The first term of a product is the product of the first terms. So `R` has no zero divisors, and the first coefficient of a unit of `R` is `1` or `−1`. Conversely, a series in `R` with first coefficient `1` or `−1` is a unit of `R`: write it as `±g(1 − s)`, where the support of `s` is above `1`, and use the geometric series `1 + s + s² + ...` (Neumann). In particular `(1 − g)⁻¹ = 1 + g + g² + ...` for `g > 1`.

From `gh − 1 = (g − 1) + g(h − 1)` we have `e_{gh} = e_g + g·e_h` and `e_{g⁻¹} = −g⁻¹e_g`. The space `Ω` has the basis `e_x`, `x ∈ X`. The `K`-linear map `ε : Ω → K`, `1 ⊗ u ↦ u`, takes `e_g` to `g − 1`.

## Section 1. The vector of a point is a ray

Let `T` be the Cayley tree of `F`, with an edge from `h` to `hx` for `h ∈ F`, `x ∈ X`. We let this edge stand for the vector `h·e_x`. By the formulas above, `e_g` is the sum of the edges on a path from `1` to `g`, where an edge counts `−1` if it is crossed backwards. And `g^i e_g` is the sum of the edges on the translated path from `g^i` to `g^{i+1}`.

For `g ≠ 1` let `u_g = (g − 1)⁻¹e_g`, a vector on the point of `g`. If `g` and `h` commute, then `(1 − h)e_g = (1 − g)e_h` (both sides are `e_g + e_h − e_{gh}`), so `u_g = u_h`. In particular `u_g = u_{g⁻¹}`. So it is enough to describe `u_g` for `g > 1`, and for `g < 1` we put `ρ_g = ρ_{g⁻¹}` and `ω_g = ω_{g⁻¹}`. For `g > 1` we have

`u_g = −(1 + g + g² + ...)e_g = −ρ_g`,

where `ρ_g` is the sum of the edges on the infinite path `1 → g → g² → ...`. This path crosses each edge only finitely often, and it goes to the end `ω_g = lim g^i` of `T`. For each edge, the number of crossings forwards minus the number of crossings backwards depends only on which side of the edge `1` and `ω_g` are. So `ρ_g` is the sum of the edges on the geodesic ray from `1` to `ω_g`, with coefficients `1` and `−1`.

If `g` and `h` commute, then `ω_g = ω_h`. If they do not commute, then `ω_g ≠ ω_h`, because the stabilizer of an end of `T` in `F` is trivial or cyclic. Then

(1) `ρ_g − ρ_h` is the sum of the edges on the geodesic line from `ω_h` to `ω_g`, with coefficients `1` and `−1`. It is not `0`.

Since `ε(u_g) = 1`, we have

(2) `ε(ρ_g) = −1`.

*Part 1.* If `g` and `h` commute, then `u_g = u_h`. If they have the same point, then `ρ_g = κρ_h` with `κ ∈ K`, by (2) `κ = 1`, and by (1) `g` and `h` commute. ∎

So a point `a` of an element has a well-defined vector `ρ_a`, and for two different points `ρ_a` and `ρ_b` are linearly independent.

## Section 2. Three points on a line

**Lemma.** Let `a, b, c` be different points of elements on one line. Then `ρ_c = Aρ_a + Bρ_b` with units `A, B` of `R` and `A + B = 1`.

*Proof.* The vectors `ρ_a, ρ_b` are a basis of the line, so there are such `A, B ∈ K`. By (2), `A + B = 1`. So

`ρ_c − ρ_b = A(ρ_a − ρ_b)`.

By (1) there is an `x ∈ X` such that the coordinate `f` of `ρ_a − ρ_b` at `e_x` is not `0`. All its coefficients are `0`, `1` or `−1`. So `f` is a unit of `R`. Let `f'` be the coordinate of `ρ_c − ρ_b` at `e_x`; it is in `R`. Then `A = f'f⁻¹ ∈ R`. Since `c ≠ b`, `A ≠ 0`, so `f' ≠ 0`. The coefficients of `f'` are `0`, `1` or `−1` by (1), so `f'` is a unit of `R`, and `A` is a unit. The same argument with `a` and `b` exchanged shows that `B` is a unit. ∎

## Section 3. Parts 2 and 3

*Part 2.* By the lemma `ρ_c = Aρ_a + Bρ_b` and `ρ_d = A_1ρ_a + B_1ρ_b` with units. Put `a' = Aρ_a` and `b' = Bρ_b`. Then `a' + b' = ρ_c`, and

`AA_1⁻¹ρ_d = a' + λb'` with `λ = AA_1⁻¹B_1B⁻¹`,

a unit of `R`. Now we look at the points `c, b` in the place of `a, b`. With `b'' = −b'` we have `a' + λb' = ρ_c + (1 − λ)b''`. By the lemma for the points `c, b, d` we have `ρ_d = A_2ρ_c + B_2ρ_b` with units `A_2, B_2`. So `d` contains `ρ_c + A_2⁻¹B_2ρ_b = ρ_c − A_2⁻¹B_2B⁻¹b''`. Since `ρ_c` and `b''` are linearly independent, `1 − λ = −A_2⁻¹B_2B⁻¹`, a unit of `R`. ∎

*Part 3.* The elements of `ℚ` commute with all elements of `K`, so to be algebraic over `ℚ` does not depend on the choice of `λ` in its conjugacy class. We show first:

(3) If `μ ∈ K`, `μ ≠ 0`, is algebraic over `ℚ`, then its first term is at `1`.

Suppose that it is at `g ≠ 1`. The first term of `μ^i` is at `g^i`. In a sum `Σ q_iμ^i` with finitely many `q_i ∈ ℚ`, not all `0`, the first terms of the summands with `q_i ≠ 0` are at different places. So the smallest of them is not cancelled, and the sum is not `0`.

Now let `λ` be as in part 2, and suppose that it is algebraic. By (3) its first term is at `1`, and since it is a unit of `R`, this term is `ε_0 = 1` or `−1`. Then `λ − ε_0` is algebraic, and if it is not `0`, its first term is not at `1`, against (3). So `λ = ε_0`, and `1 − λ` is `0` or `2`. This is not a unit of `R`. ∎

## Section 4. Part 4

For a finite set `A ⊂ F` let `r(A)` be the smallest rank of a subgroup that contains `A`. For a field `k` let `D_k` be the universal skew field of fractions of `k[F]`, `Ω_k = D_k ⊗_{k[F]} I_{k[F]}`, and `e_g = 1 ⊗ (g − 1) ∈ Ω_k`.

**Theorem** (Jaikin-Zapirain, arXiv 2403.09515v2, Theorem 3.12). *If `k` has characteristic 0 or 2, then for each finite `A ⊂ F` the vectors `e_g`, `g ∈ A`, span a space of dimension `r(A)`.*

(He writes it as follows. Let `H = ⟨A⟩`. Then `r(A) = rk(H) − dim Tor_1(D_k, I_{k[F]}/J)`, where `J` is the left ideal of `k[F]` generated by `I_{k[H]}`. The span in question is the image of `D_k ⊗ J → D_k ⊗ I_{k[F]}`. The left side has dimension `rk(H)`, because `J ≅ k[F] ⊗_{k[H]} I_{k[H]}` is free of this rank. The kernel is `Tor_1(D_k, I_{k[F]}/J)`, because `I_{k[F]}` is free. If `F` has infinite rank, we work in a free factor of finite rank that contains all elements in question. This does not change `r(A)`, because there is a retraction onto the free factor.)

Suppose that there are `p, q, r` as in part 4. Let `k = ℚ` or `k = 𝔽_2`. By the assumptions and the theorem, `e_a, e_b, e_c, e_d` span a space of dimension 3 in `Ω_k`, and each three of them are linearly independent. So there are vectors `α, β, γ, δ`, multiples of `e_a, e_b, e_c, e_d` and all different from `0`, with

`α + β + γ + δ = 0`.

The vector `e_p` is not `0`, and it is in the span of `e_a, e_b` and in the span of `e_c, e_d`. These two spaces of dimension 2 are different, so they meet in a space of dimension 1. It contains `α + β = −(γ + δ)`, which is not `0`. So `e_p` is a multiple of `α + β`. In the same way `e_q` is a multiple of `α + γ`, and `e_r` is a multiple of `β + γ = −(α + δ)`. All these factors are different from `0`. So the span of `e_p, e_q, e_r` is the span of

`α + β, α + γ, β + γ`.

If `k = 𝔽_2`, the sum of these three vectors is `0`, so this space has dimension 2. If `k = ℚ`, it contains `(α + β) + (α + γ) − (β + γ) = 2α`, so it contains `α, β, γ` and has dimension 3. By the theorem `r({p, q, r})` would be both 2 and 3. This is a contradiction. ∎
