---
rg: 2
id: every-group-lives-in-an-ordered-unitary-cover-proof
kind: route
title: "Put each unitary next to its complex conjugate, so that all windings cancel and the lifts multiply exactly"
target: every-group-lives-in-an-ordered-unitary-cover
requires: []
---

**Quoted.** For a II_1 factor `N` with trace `τ`, the map that sends a closed path `l` in the unitary group `U(N)` to `D(l) = ∫ τ(-i l' l^(-1))` is an isomorphism from `π_1(U(N))` to the real numbers, up to a normalization. H. Araki, M.-S. B. Smith and L. Smith, Comm. Math. Phys. 22 (1971). *(From memory.)* So a closed path with `D(l) = 0` is contractible.

**1. The factor.** All nontrivial conjugacy classes of `G * F_2` are infinite, so `M = L(G * F_2)` is a II_1 factor. It contains `G` as unitary elements `u_g`. Let `M^c` be the conjugate algebra, and let `N` be the 2 x 2 matrices over the tensor product of `M` and `M^c`. Let `v_g` be the diagonal matrix with entries `u_g ⊗ 1` and `1 ⊗ conj(u_g)`. Then `g ↦ v_g` is an injective homomorphism into `U(N)`.

**2. The lift.** The unitary group of `M` is connected in norm. Choose a path `p_g` in it from 1 to `u_g`. The path with diagonal entries `p_g ⊗ 1` and `1 ⊗ conj(p_g)` defines a lift of `v_g` to the universal cover. The lifts of `g`, `h` and `gh` differ by a closed path of the form `l ⊗ 1` and `1 ⊗ conj(l)`, where `l` is a closed path in `U(M)`. Its value of `D` is `(D(l) - D(l))/2 = 0`. So it is contractible, and the lifts multiply exactly as in `G`.

**3. The order.** It is preserved by multiplication from both sides, because `-i u' u^(-1)` is changed only by conjugation with a unitary. If `g ≤ h ≤ g`, the two paths form a closed path in the cover, so a contractible one below. Its integral of `τ(-i u' u^(-1))` is 0, the integrand is at least 0, and `τ` is faithful. So `u' = 0` and `g = h`. QED
