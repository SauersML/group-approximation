---
rg: 2
id: proper-actions-have-discrete-lorentz-part-proof
kind: route
title: A rotation with a hyperbolic companion produces both signs
target: proper-actions-have-discrete-lorentz-part
requires: [opposite-translations-exclude-proper-actions]
---
Assume the hypotheses, and suppose that `γ ↦ B_γ` is not injective or that its image is not discrete. We look for a contradiction. Let `𝐇` be the Zariski closure of `{(A_γ, B_γ)}` in `GL_3(R) × SO(2,1)`; its commutator subgroup is dense in `SL_3(R) × SO(2,1)`.

## 1. Signs

Call `γ` hyperbolic if `B_γ` is hyperbolic and `A_γ` has no eigenvalue of absolute value `1`. Let `e^+`, `e^-` be null vectors in the future cone that span the expanding and the contracting line of `B_γ`. Let `v_γ` be the vector with `⟨v_γ, v_γ⟩ = 1` that is orthogonal to both and for which `(e^-, v_γ, e^+)` is a positive basis. Then `B_γv_γ = v_γ`. Since `SO°(2,1)` preserves the future cone and the orientation, `v_{tγt^{-1}} = B_tv_γ`. Exchanging `e^+` and `e^-` gives `v_{γ^{-1}} = -v_γ`.

A hyperbolic `γ` is good in the sense of [[opposite-translations-exclude-proper-actions]], with neutral space `M_o = R^{2,1}` and `n_γ = v_γ`. Let `α(γ)` be its neutral translation. In form (I), `α(γ) = ⟨f_γ(p), v_γ⟩`, where `p` is the fixed point of `y ↦ A_γy + a_γ`; in form (II), `α(γ) = ⟨b_γ, v_γ⟩`. We have

(1) `α(tγt^{-1}) = α(γ)` for `t in Γ`, and `α(γ^{-1}) = α(γ)`.

The first holds because `t` carries the fibre over `p` to the fibre over the new fixed point by a map `v ↦ B_tv + const`, and the second because both the translation and `v_γ` change sign.

**Claim 1.** *If there are hyperbolic `g, h in Γ` with `α(g)α(h) < 0`, the action is not properly discontinuous.* By (1) we may replace `g` or `h` by its inverse. So we may assume that the expanding space `A_1^+(g)` of `A_g` and the contracting space `A_1^-(h)` of `A_h` in `R^3` have dimension at least `2`. By (1) and Zariski density we may replace `h` by a conjugate such that `A_1^+(g) + A_1^-(h) = R^3` and the null lines `Re^+(g)` and `Re^-(h)` are different. This is condition (a). Let `n` be the vector `v` that belongs in the same way to the pair `e^- = e^-(h)`, `e^+ = e^+(g)`. For a fixed null vector `e^+` in the future cone, the plane orthogonal to `e^+` contains `e^+`, and the vectors `v` with `⟨v,v⟩ = 1` in it form two lines `±v + Re^+`. The null rays different from `R_{>0}e^+` form a connected set, so by continuity all of them give a vector in the same line. So `n - v_g in Re^+(g)`, and in the same way `n - v_h in Re^-(h)`. The vectors `e^+(g), n, e^-(h)` form a basis. This is condition (b). Condition (c) is the assumption. If `g^i = h^{-j}` with `i, j >= 1`, then `Re^+(g) = Re^-(h)`, which we excluded; this is (d). ∎

## 2. An element `w` with bounded Lorentz part

For `A in GL_3(R)` let `P(A) = det(A - 1)det(A + 1)det(A - (det A)1)`. *If `P(A) != 0`, then `A` has no eigenvalue of absolute value `1`.* This is clear for real eigenvalues. If a nonreal `λ` with `|λ| = 1` is an eigenvalue, so is its conjugate, and the third eigenvalue is `det A`, against `P(A) != 0`. On `SL_3(R)` the polynomial `P` is not identically `0`; take a diagonal matrix with entries `2, 3, 1/6`.

**Claim 2.** *There is `w in Γ` with `P(A_w) != 0` such that `B_w` is `1` or a rotation about a timelike axis (an elliptic element).*

*First case: `Γ_1 = {γ : B_γ = 1}` is not trivial.* The Zariski closure of `{A_γ : γ in Γ_1}` is normalized by a group that is dense in `SL_3(R)` up to scalars. By injectivity of `γ ↦ (A'_γ, B_γ)` it is not contained in the scalar matrices. So the commutators of its elements with `SL_3(R)` generate a nontrivial normal subgroup of `SL_3(R)`, which is `SL_3(R)`. So the closure contains `SL_3(R)`, and some `w in Γ_1` has `P(A_w) != 0`.

*Second case: `Γ_1 = 1`, and the image of `B` is not discrete.* The closure of the image is a closed subgroup of positive dimension, and its Lie algebra is invariant under a Zariski dense subgroup of `SO(2,1)`. So it is an ideal, and the image is dense in `SO°(2,1)`.

*For every nonempty open set `O` in `SO°(2,1)` the set `{(A_γ, B_γ) : B_γ in O}` is Zariski dense in `𝐇`.* For a neighbourhood `N` of `1` let `Z_N` be the Zariski closure of `{(A_γ, B_γ) : B_γ in N}`. It becomes smaller with `N`, so it is the same set `Z` for all sufficiently small `N`. If `N'N' ⊆ N`, then `Z_{N'}Z_{N'} ⊆ Z_N`, so `ZZ ⊆ Z`. A nonempty Zariski closed subsemigroup of an algebraic group is a group. Now let `γ in Γ`, and let `N` be small. Since `SO°(2,1)` is connected, `B_γ` is a product of elements of `N`; approximating all but the last factor by elements `B_{γ_i}` we write `γ` as a product of elements `γ_i` with `B_{γ_i} in N`. So `Z` contains `(A_γ, B_γ)`, and `Z = 𝐇`. Finally let `B_{γ_0} in O` and `B_{γ_0}N ⊆ O`. Then the closure in question contains `(A_{γ_0}, B_{γ_0})𝐇 = 𝐇`.

Let `O` be the set of rotations about timelike axes, different from `1`. It is open, since these are the elements of `SO°(2,1)` with trace less than `3`. As `P` does not vanish identically on the projection of `𝐇` to `GL_3(R)`, there is `w` with `B_w in O` and `P(A_w) != 0`. ∎

## 3. The translation of `w`

Let `w` be as in Claim 2. We have `R^{2,1} = ker(B_w - 1) ⊕ im(B_w - 1)`. In form (I) let `p` be the fixed point of `y ↦ A_wy + a_w`, and let `u` be the component of `f_w(p)` in `ker(B_w - 1)`. In form (II) let `u` be the component of `b_w` in `ker(B_w - 1)`.

*`u != 0`.* Otherwise the affine map by which `w` acts on `{p} × R^{2,1}`, or on `R^{2,1}`, has a fixed point. In form (II) there is then also a fixed point in the fibre `R^3` over it, because `A_w - 1` is invertible. But `w != 1` has infinite order and has no fixed point in `X`.

Let `R^3 = P_w ⊕ N_w` be the decomposition into the expanding and the contracting subspace of `A_w`.

**Claim 3.** *There is `g in Γ` such that `B_g` is hyperbolic, `⟨u, v_g⟩ != 0`, `A_gP_w ∩ N_w = 0` and `A_g^{-1}P_w ∩ N_w = 0`.* The set of `g in Γ` with `B_g` hyperbolic is Zariski dense in `𝐇`. There is one such `g_0`, because a subgroup of `SO°(2,1)` without hyperbolic elements fixes a point of the closed hyperbolic disc and is not Zariski dense. For all `λ in Γ` with `B_λe^+(g_0) ∉ Re^-(g_0)` the elements `g_0^kλ` have hyperbolic Lorentz part for all large `k`. The Zariski closure of `{g_0^k : k >= k_0}` contains `1`, so the closure of the set of all these `g_0^kλ` contains `λ`; and these `λ` are dense. The other conditions are given by polynomials that do not vanish: the vector `v_g` is a multiple of the vector that corresponds to the matrix `B_g - B_g^{-1}` under the `SO°(2,1)`-equivariant isomorphism between the Lie algebra `𝔰𝔬(2,1)` and `R^{2,1}`; so `⟨u, v_g⟩ = 0` is a polynomial condition on `B_g`, and it is not satisfied by all elements of `SO(2,1)`. The last two conditions are satisfied by an open dense set of matrices in `SL_3(R)`. ∎

## 4. Both signs

Let `g` be as in Claim 3. Choose `k_1 < k_2 < ...` with `B_w^{k_i} → 1`; if `B_w = 1` take all `k`. In the following `k` runs through this sequence.

**Claim 4.** *For large `k` the element `gw^k` is hyperbolic, and `α(gw^k) = k⟨u, v_g⟩ + o(k)`.*

*The part in `R^3`.* Since `A_gP_w ∩ N_w = 0`, the map `A_gA_w^k` for large `k` sends a closed cone around `A_gP_w` into its interior and stretches its vectors by a factor that tends to infinity, and the inverse map does the same for a cone around `N_w`. So `dim P_w` eigenvalues have absolute value tending to infinity, and `dim N_w` eigenvalues tend to `0`. In particular `A_{gw^k}` has no eigenvalue of absolute value `1` for large `k`.

*The Lorentz part.* `B_{gw^k} = B_gB_w^k → B_g`, so it is hyperbolic for large `k`, and `v_{gw^k} → v_g`.

*Form (II).* `w^k` acts on `R^{2,1}` by `v ↦ B_w^kv + ku + O(1)`, because the sums `Σ_{i<k} B_w^iv'` are bounded for `v' in im(B_w - 1)`. So `gw^k` acts with translation part `kB_gu + O(1)`, and

`α(gw^k) = k⟨B_gu, v_{gw^k}⟩ + O(1) = k⟨B_gu, v_g⟩ + o(k) = k⟨u, B_g^{-1}v_g⟩ + o(k) = k⟨u, v_g⟩ + o(k)`.

*Form (I).* Let `p'` be the fixed point of `gw^k` in `R^3`, and write `p' = p + A_w^{-k}ξ + η` with `ξ in P_w`, `η in N_w`. Then `w^kp' = p + ξ + A_w^kη`, and the condition `g(w^kp') = p'` reads

`p + η + A_w^{-k}ξ = g(p + ξ + A_w^kη)`.

Without the two small terms it has exactly one solution `(ξ, η)`, because `A_gP_w ⊕ N_w = R^3`. So for large `k` the solutions `ξ, η` are bounded. Hence `|w^ip' - p| <= C(e^{-ci} + e^{-c(k-i)})` for `0 <= i <= k`, and

`f_{w^k}(p') = Σ_{i=0}^{k-1} B_w^{k-1-i}f_w(w^ip') = Σ_{i=0}^{k-1} B_w^{k-1-i}f_w(p) + O(1) = ku + O(1)`.

Over `p'` the element `gw^k` acts by `v ↦ B_gB_w^kv + B_gf_{w^k}(p') + f_g(w^kp')`, with translation part `kB_gu + O(1)`. The rest is as in form (II). ∎

By Claim 3, Claim 4 also applies to `g^{-1}`: `α(g^{-1}w^k) = k⟨u, v_{g^{-1}}⟩ + o(k) = -k⟨u, v_g⟩ + o(k)`. So for large `k` the hyperbolic elements `gw^k` and `g^{-1}w^k` have opposite signs. By Claim 1 the action is not properly discontinuous, a contradiction. So `B` is injective with discrete image.

## 5. The consequence

A finitely generated torsion-free discrete subgroup of `SO°(2,1)`, the isometry group of the hyperbolic plane that preserves orientation, is a free group or the fundamental group of a closed surface. If `Γ\X` were compact, then `Γ` would be finitely generated of cohomological dimension `6`. ∎
