---
rg: 2
id: bad-points-bound-the-eigenvalues-in-the-gap-proof
kind: route
title: "Where the relations hold, the form of L² - λL is not negative; on the slow patterns it is negative; so the two spaces meet only in 0"
target: bad-points-bound-the-eigenvalues-in-the-gap
requires: []
---
Notation as in the claim. In the real group ring of the free group `F` let `L = 1 - (1/2|S|)Σ_{s ∈ S}(s + s^{-1})`. Its image in `R[Γ]` is `Δ`, since `S` is symmetric. Lift the elements in the identity `Δ² - λΔ = Σ_i η_i^* η_i` to elements `ξ_i ∈ R[F]`. The kernel of `R[F] -> R[Γ]` is spanned by differences of words with the same image. So

    L² - λL = Σ_i ξ_i^* ξ_i + R,    R = Σ_j c_j (u_j - v_j),

a finite sum with real `c_j`. (This is identity (2) of `kun-expander-theorem-with-linear-rate-proof`, multiplied by 4, with `L = 2D`, `λ = 2κ`.)

**Matrices.** Let `F` act by unitary operators on a real or complex Hilbert space `H`. Then `ξ_i^*` acts as the adjoint of `ξ_i`, and `L` is self-adjoint with `0 ≤ L ≤ 2`, since `L = (1/4|S|)·Σ_s [(1 - s)^*(1 - s) + (1 - s^{-1})^*(1 - s^{-1})]`. Let `W = {f : u_j f = v_j f for all j}`. This is a closed subspace, and `R` is 0 on it. So for `f ∈ W`

    ⟨(L² - λL)f, f⟩ = Σ_i ‖ξ_i f‖² ≥ 0.

Let `E` be the image of the spectral projection of `L` for `(0, λ)`. The function `t² - λt` is negative on `(0, λ)`. So `⟨(L² - λL)f, f⟩ < 0` for every `f ≠ 0` in `E`. Hence `E ∩ W = 0`. So the map `E -> H/W` is injective, and `dim E ≤ codim W`.

**Permutations.** Let `F` act on `V`, and on `ℓ²(V)` by `w δ_x = δ_{wx}`. For `x ∉ B` we have `u_j δ_x = v_j δ_x` for all `j`. So `W` contains all functions that are 0 on `B`, and its codimension is at most `|B|`. In finite dimension `dim E` is the number of eigenvalues in `(0, λ)`, counted with multiplicity.

The kernel of `L` consists of the vectors that are fixed by all `s`, by the formula for `L` above; for permutations these are the functions that are constant on orbits. ∎
