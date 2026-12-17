---
rg: 2
id: every-group-lives-in-an-ordered-unitary-cover-proof
kind: route
title: "Put each unitary next to its complex conjugate, so that all windings cancel and the lifts multiply exactly"
target: every-group-lives-in-an-ordered-unitary-cover
requires: []
---

**Quoted.** For a II_1 factor `N` with trace `τ`, the map that sends a closed path `l` in the unitary group `U(N)` to `D(l) = ∫ τ(-i l' l^(-1))` is an isomorphism from `π_1(U(N))` to the real numbers, up to a normalization. H. Araki, M.-S. B. Smith and L. Smith, Comm. Math. Phys. 22 (1971), 71-88. *(Abstract seen, proof not read.)* So a closed path with `D(l) = 0` is contractible.

**1. The factor.** All nontrivial conjugacy classes of `G * F_2` are infinite, so `M = L(G * F_2)` is a II_1 factor. It contains `G` as unitary elements `u_g`. Let `M^c` be the conjugate algebra, and let `N` be the 2 x 2 matrices over the tensor product of `M` and `M^c`. Let `v_g` be the diagonal matrix with entries `u_g ⊗ 1` and `1 ⊗ conj(u_g)`. Then `g ↦ v_g` is an injective homomorphism into `U(N)`.

**2. The lift.** The unitary group of `M` is connected in norm. Choose a path `p_g` in it from 1 to `u_g`. The path with diagonal entries `p_g ⊗ 1` and `1 ⊗ conj(p_g)` defines a lift of `v_g` to the universal cover. The lifts of `g`, `h` and `gh` differ by a closed path of the form `l ⊗ 1` and `1 ⊗ conj(l)`, where `l` is a closed path in `U(M)`. Its value of `D` is `(D(l) - D(l))/2 = 0`. So it is contractible, and the lifts multiply exactly as in `G`.

**3. The order.** It is preserved by multiplication from both sides, because `-i u' u^(-1)` is changed only by conjugation with a unitary. If `g ≤ h ≤ g`, the two paths form a closed path in the cover, so a contractible one below. Its integral of `τ(-i u' u^(-1))` is 0, the integrand is at least 0, and `τ` is faithful. So `u' = 0` and `g = h`.

**4. Monotone functions.** Let `φ ≥ 0` be a smooth function on the circle, with mean `m`. Write `φ = m + f'`, with the derivative taken in the angle. For a path `u` with `u' u^(-1) = iK` let `I(u) = ∫ τ(φ(u) K)`. The derivative of `τ(f(u))` along the path is `τ(f'(u) K)`, so

    I(u)  =  τ(f(end)) - τ(f(start)) + m ∫ τ(K).

This depends only on the two ends in the cover. If `K ≥ 0`, then `τ(φ(u) K) ≥ 0`. So `I`, taken from 1 to `g`, is a monotone function of `g`. In the cover of `U(n)` these functions are the smoothed counts of the eigenvalues that pass an angle.

**5. The norm.** Let `B` be self-adjoint with `||B|| < π`, and let `b` be the end of the path `exp(irB)`, `0 ≤ r ≤ 1`, in the cover. *Claim: if `1 ≤ b`, then `B ≥ 0`.* Take `φ` zero at the angles from 0 to `π` and positive strictly between `-π` and 0. Along `exp(irB)` the value of `I` is `τ(F(B))`, where `F(x)` is the integral of `φ` from 0 to `x`. This `F` is 0 on `[0, π)` and negative on `(-π, 0)`. By step 4, `τ(F(B)) ≥ 0`. So `F(B) = 0`, because `τ` is faithful, and hence `B ≥ 0`.

Now let `g` be the end of `exp(irA)` with `||A|| < π/2`, and let `0 ≤ t < π/2`. If `||A|| ≤ t`, then `c_(-t) ≤ g ≤ c_t`, by the paths with generators `A + t` and `t - A`. Conversely, if `c_(-t) ≤ g ≤ c_t`, then the claim for `B = A + t` and for `B = t - A` gives `||A|| ≤ t`. QED
