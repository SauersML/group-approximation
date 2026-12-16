---
rg: 2
id: cheap-copies-give-a-calming-machine-proof
kind: route
title: The moves of N commuting copies are perpendicular, so the average copy moves a vector the square root of N times less than all copies together
target: cheap-copies-give-a-calming-machine
requires:
  - calming-machines-reverse-in-finite-dimension
  - two-tapes-linear-diagonal
---

This is Lemma 4 (with Detail B) of `notes/short-proof/lamps.tex` as it stood in commit `c32d05113`, written for exact unitary representations, where no error terms occur, and with a simpler average. Example 2 uses the construction of the group there (Lemma 2 and equation (2)), not the theorem that it has no imitation.

**Proof of the theorem.** Fix a unitary representation of `G` and a vector `v`. Write `E = E_S(v)`. A product `a` of `m` elements of `S` satisfies `|av - v| ≤ mE`.

For `s ∈ S` and `j < N` let `P_j^s` be the product of the commuting projections `(1 + s_i)/2`, `i ≠ j`, and `(1 + r_s)/2`. It is an orthogonal projection, and by 1 and 2 it commutes with every `s'_j`, `s' ∈ S`. The involutions `s_0, ..., s_(N-1), r_s` commute. The vector `P_j^s (1 - s_j)v/2` is the component of `v` on which `s_j` acts as `-1` and the others as `1`. On it `D_s = s_0 ... s_(N-1) r_s` acts as `-1`. For different `j` these components are perpendicular, so by 4

    Σ_j |P_j^s (1 - s_j)v|^2 ≤ |(1 - D_s)v|^2 ≤ k^2 E^2.      (1)

Let `M_j = (1/|S|) Σ_(s∈S) P_j^s`, so `0 ≤ M_j ≤ 1`, and for `q ≥ 1` let `R_j = M_j^q`. For every vector `u`

    |(1 - P_j^s)R_j u|^2 = ⟨(1 - P_j^s)R_j u, R_j u⟩ ≤ |S| ⟨(1 - M_j)M_j^(2q) u, u⟩ ≤ |S|/(2q + 1) · |u|^2,

since `t^(2q)(1 - t) ≤ 1/(2q + 1)` for `0 ≤ t ≤ 1`. Taking adjoints, `‖R_j(1 - P_j^s)‖ ≤ η_q = (|S|/(2q + 1))^(1/2)`.

Let `Λ = (1/N) Σ_j W_j R_j`. This is a convex combination of elements of `A`. By 3, `s_0 W_j = W_j s_j`, and `s_j` commutes with `R_j`. So

    (1 - s_0)Λv = (1/N) Σ_j W_j R_j (1 - s_j)v,      R_j(1 - s_j)v = R_j P_j^s (1 - s_j)v + R_j(1 - P_j^s)(1 - s_j)v.

Let `k'` bound the lengths of all `s_j` as words in `S`. By (1) and the Cauchy--Schwarz inequality

    |(1 - s_0)Λv| ≤ (1/N) Σ_j (|P_j^s(1 - s_j)v| + η_q k' E) ≤ (k/√N + η_q k')E.      (2)

The number `k'` depends on the table only, so for large `q` the factor in (2) is at most any given `ρ > k/√N`. Choose `ρ` with `θ = √|S| ℓρ < 1`. By 5, `|(gsg^(-1) - 1)Λv| ≤ ℓ max_(s') |(s'_0 - 1)Λv| ≤ ℓρE`, hence

    E_S(g^(-1)Λv)^2 = Σ_s |(gsg^(-1) - 1)Λv|^2 ≤ |S| ℓ^2 ρ^2 E^2 = θ^2 E^2 .

And `|Λv - v| ≤ KE`, where `K` bounds the lengths of the elements of `A` that occur in `Λ`. None of the constants depends on the representation. ∎

**Example 1.** Let `C` be the Cantor set of binary sequences, `R = [0] × C`, and let `A` be the group of elements of `2V` supported in `R`; in `A` we drop the first letter `0` of the first coordinate. `A` is isomorphic to `2V`, which is finitely generated and simple (Brin). The conjugates in `A` of one transposition of rectangles generate a normal subgroup, which is `A`; as `A` is finitely generated, finitely many of them suffice. Let `S` be such a finite set of involutions that also contains the involution `h` that exchanges the prefixes `01` and `10` of the first coordinate.
For a word `i` of length `m ≥ 2` let `s_i ∈ A` be the copy of `s` inside the prefix `i` of the first coordinate. Copies in different prefixes commute, and `W_i`, which exchanges the prefixes `i` and `0^m`, conjugates `s_i` to `s_(0^m)` for every `s`. Put `r_s = 1`. By `two-tapes-linear-diagonal` the product of all `s_i`, `|i| = m`, has length `O(m)` in `S`.
Let `t ∈ 2V` replace the prefixes `0, 10, 11` of the first coordinate by `00, 01, 1`, and `g = t^m`. It sends `(0u, w)` to `(0 0^m u, w)`, so `gsg^(-1) = s_(0^m)`, and `ℓ = 1`. For large `m` we have `√|S| · O(m) < 2^(m/2)`, so `(S, g)` is a calming machine.

Let `y ∈ A` be the element of order 3 that permutes the prefixes `01 -> 10 -> 11 -> 01` cyclically. It commutes with `gAg^(-1)`, whose elements are supported in the prefix `0^m`, `m ≥ 2`. So `x = g^(-1)yg` commutes with `A`. And `hyh^(-1) = y^(-1)`. By part 2 of the corollary of `calming-machines-reverse-in-finite-dimension`, every homomorphism to an MF group kills `y`, and as `2V` is simple, it is trivial.

**Example 2.** We use the notation of `notes/short-proof/lamps.tex` in the same commit. By Lemma 2 there, `S` is a finite set of involutions, and for `s ∈ S` the copies `s_j` and `s_(P)`, `P ⊆ {0, 1, 2, ...}` finite or cofinite, are in `A = ⟨S⟩`; so are the swaps `W_j`. For any `N` put `r_s = s_({N, N+1, ...})`. Then 1, 2 and 3 hold, and `s_0 ... s_(N-1) r_s = s_ℕ`, whose length is at most a number `k` that does not depend on `N`. (`r_s = s_ℕ s_0 ... s_(N-1)` is in `A`.)
Let `i ≠ j` be two of the numbers `0, 1, 2`, and `g_(ij) = p_j^(-1) p_i σ`. By equation (2) there, `g_(ij) b g_(ij)^(-1) = (b_i)_0` for `b ∈ A`. If `s_i` is a product of at most `ℓ` elements of `S`, then `(s_i)_0` is a product of at most `ℓ` elements `s'_0`. So 5 holds with `ℓ` independent of `N`, and for large `N` each `(S, g_(ij))` is a calming machine.

Suppose that a homomorphism from the group to an MF group does not kill `c`. As in the proof of part 1 of the corollary we get unitary matrices `u_n(h)` of size `k_n`, asymptotically multiplicative in operator norm, with `‖u_n(c) + 1‖ -> 0`. Let `𝒲` be the set of all sequences of matrices `m_n` with `Tr(m_n^*m_n) = k_n` that asymptotically commute with `A` in the norm `|m|/√k_n`. The group acts on sequences by conjugation.
By the theorem on calming machines `g_(ij)𝒲 = 𝒲`, that is, `p_iσ𝒲 = p_j𝒲` for `i ≠ j` in `{0, 1, 2}`. (Asymptotic multiplicativity is all that is used here.) So `p_0σ𝒲 = p_2𝒲 = p_1σ𝒲 = p_0𝒲`, and `σ𝒲 = 𝒲`. The sequence `u_n(x)` is in `𝒲`, since `x` commutes with `A`. So it is in `σ𝒲`: it asymptotically commutes with `σzσ`, `z ∈ A`. Conjugating by `p_0`, which commutes with `x`, it asymptotically commutes with `w = p_0σzσp_0^(-1)`. But `wx = cxw`, so `u_n(w)u_n(x)u_n(w)^* + u_n(x)` tends to `0`. This is a contradiction. ∎
