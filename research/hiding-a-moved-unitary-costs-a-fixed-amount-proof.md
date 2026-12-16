---
rg: 2
id: hiding-a-moved-unitary-costs-a-fixed-amount-proof
kind: route
title: "Average the displacement of b over the list until it almost commutes with it, and use it as a weight"
target: hiding-a-moved-unitary-costs-a-fixed-amount
requires: []
---

The plan is that of Section 4 of `notes/short-proof/lamps.tex` in [commit 78e3865458](https://github.com/SauersML/group-approximation/blob/78e3865458/notes/short-proof/lamps.tex) (later versions differ), where `wb = -bw`. There the displacement `|wbw^* - b|^2` is the number 4. Here it is a matrix `e`. The new point is to average `e` over the list `Y` until it almost commutes with `Y`, and then to use it as a weight in every step.

## 0. Facts about lists and scores

For a list `X` let `C_X = Σ |x_k><x_k|`, a positive operator on `M_d`. Two lists are rotations of each other if and only if they have the same `C_X`. If `X` is symmetric, `C_X(u^*) = C_X(u)^*`, so every eigenspace has an orthonormal basis of self-adjoint matrices; eigenvectors `v` scaled so that `|v|^2` is the eigenvalue are the pieces. They are unique up to rotations among pieces of equal size, and rotating the `F_h` in the same way shows that the score does not depend on the choice.

If `(b_i)` is bounded, then `Σ_i |y b_i|^2 <= |y|^2` and `Σ_i |b_i y|^2 <= |y|^2` for each matrix `y`, with equality for a full list. So in a list of products in which all factors but one run through bounded lists, the norm of the whole list is at most the norm of the remaining one. This is used all the time below. Products and mixtures of full (bounded) lists are full (bounded).

**(0.1)** Suppose `D` consists of pairwise orthogonal `d_i ≠ 0` with `|d_i|^2 = a'_i`. For one pair `i, h` the value `y = F_h(d_i)` costs `|y - d_i v_h|^2 + (a_h/a'_i)|y|^2`. So the best rule is `F_h(d_i) = a'_i/(a_h + a'_i) d_i v_h`, `F_h(u) = 0` for `u` orthogonal to all `d_i`, and

    m_X(D) = Σ_(i,h) a_h/(a_h + a'_i) |d_i v_h|^2.

If `D` is full and symmetric with pieces `d_i`, then `Σ |d_i v_h|^2 = 1` and `|d_i v_h| = |(d_i v_h)^*| = |v_h d_i|`. So `m_X(D) + m_D(X) = 1`.

From now on `v_h`, `a_h` are the pieces of `Y`. Rotating `Y` rotates `wYw^* - Y` and the lists in `H_K(Y,b)`, so we may take `Y = (v_h)`. Put `q_ih = a_i/(a_i + a_h)`; so `q_ih + q_hi = 1`. For a rule `Φ = (Φ_h)` put `||Φ||^2 = Σ_h a_h |Φ_h|^2`; for a finite family of rules add up the squares. The best rule for guessing `Y` from `Y` is `F_h(v_i) = q_ih v_i v_h`. With

    ζ_ih = √(a_i a_h)/(a_i + a_h) v_i v_h,       ||TF||^2 = Σ_(i,h) |T(ζ_ih)|^2

for every linear map `T` on `M_d` (applied to the outputs). The coefficients of `ζ_ih` are at most `1/2`, so `Σ ζ_ih ζ_ih^* <= 1/4`.

For a matrix `φ` let `L_φ` be left multiplication by `φ`. If `Φ` is a full list and `G` a rule, then `Σ_(φ in Φ) ||G L_φ||^2 = ||G||^2`, by `Σ φφ^* = 1`, and `Σ_(φ in Φ) ||L_φ G||^2 = ||G||^2`, by `Σ φ^*φ = 1`.

## 1. A hidden front factor

Each of the `N = 2K+2` lists in `H = H_K(Y,b)` has the form `ΦY` with a full list `Φ`: these are `(1)`, `YY`, `Y Q Y^(k-1)` and `Y^k Q`. Let `B` be a best rule for `H`, and for each of the lists put

    d_Φ^2 = Σ_(φ in Φ) ( Σ_(i,h) |B_h(φ v_i) - φ F_h(v_i)|^2 + ||B L_φ - L_φ F||^2 ).

**(1.1)** `Σ_Φ d_Φ^2 = N (m_Y(H) - 1/2)`.

*Proof.* Let `k_φ(G) = Σ_(i,h) |G_h(v_i) - φ v_i v_h|^2 + ||G||^2`. As in (0.1), this quadratic function of `G` is smallest at `G = L_φ F`, so `k_φ(G) - k_φ(L_φ F) = Σ |(G - L_φ F)_h(v_i)|^2 + ||G - L_φ F||^2`. Now `Σ_(φ in Φ) ||BL_φ||^2 = ||B||^2` gives `N m_Y(H) = Σ_Φ Σ_φ k_φ(BL_φ)`, and `Σ φ^*φ = 1` gives `Σ_(φ in Φ) k_φ(L_φ F) = k_1(F) = m_Y(Y) = 1/2`. ∎

Put `s^2 = N(m_Y(H) - 1/2)`. Let `β, θ` be the numbers `d_Φ` for `Φ = (1)` and `Φ = YY`. So `||B - F|| <= β <= s` and `θ <= s`. For `0 <= k < K` let `Ψ_k = Y (b) Y^k`, the list of all `v_l b v_(j_1) ... v_(j_k)`. It is full. The list `YQY^k` consists of `Ψ_k` and the same list with `b^*`, both divided by `√2`. So

    γ_k := ( Σ_(φ in Ψ_k) ||B L_φ - L_φ F||^2 )^(1/2) <= √2 s.

## 2. The rule F is small where b is moved

Write `y' = wyw^*` for a matrix `y`, and `e = (b - b')^*(b - b')`. So `0 <= e <= 4` and `τ(e) >= κ^2`. Let `E(y) = Σ_h v_h y v_h`. This map is linear, positive, unital, preserves `τ`, and `<E(x), y> = <x, E(y)>`. Put

    z = (1/K) Σ_(0 <= k < K) E^k(e),      so   0 <= z <= 4,   τ(z) = τ(e) >= κ^2.

**(2.1)** `c := ( Σ_h |z v_h - v_h z|^2 )^(1/2) <= 6/√K`.

*Proof.* Multiplying out, `c^2 = 2τ(z^2) - 2τ(zE(z)) = 2τ(z(z - E(z))) = (2/K) τ(z(e - E^K(e)))`. As `z, e, E^K(e)` lie between 0 and 4, both `τ(ze)` and `τ(zE^K(e))` lie between 0 and 16. So `c^2 <= 32/K`. ∎

**(2.2)** `||L_z F|| <= 2η`, where `η = 2(1+√2)s + 2ε + Kε/2`.

*Proof.* Fix `k < K`, and let `φ` run through `Ψ_k`. Then

    ||(F L_φ)_φ - (L_φ F)_φ|| <= ||((F-B)L_φ)_φ|| + ||(BL_φ - L_φ F)_φ|| <= β + γ_k.

Let `W` be the map `y -> y'`, applied to the outputs of rules; it changes no norms. We have `(v_i v_h)' - v_i v_h = (v_i' - v_i)v_h' + v_i(v_h' - v_h)`, a list of norm at most `2ε`, so `||WF - F|| <= ε`. Hence `||(WFL_φ)_φ - (FL_φ)_φ|| = ||WF - F|| <= ε`. Also `W L_φ F = L_(φ') WF`, and `Σ φ'^*φ' = 1`; so `||(WL_φ F)_φ - (L_(φ') F)_φ|| = ||WF - F|| <= ε`. Going from `L_φ F` to `F L_φ`, to `WFL_φ`, to `WL_φ F`, to `L_(φ')F`, we get

    ( Σ_φ Σ_(i,h) |(φ' - φ) ζ_ih|^2 )^(1/2) = ||(L_(φ')F)_φ - (L_φ F)_φ|| <= 2(β + γ_k) + 2ε.

In `φ' = v_l' b' v_(j_1)' ... v_(j_k)'` replace the `k+1` factors `v'` by `v`, one after another. Each step changes the list `(φ' ζ_ih)` by at most `ε/2`: the factors to the left run through full lists, and what stands to the right of the changed factor is a list `(r)` with `Σ rr^* <= 1/4`. So

    ( Σ |v_l (b' - b) v_(j_1) ... v_(j_k) ζ_ih|^2 )^(1/2) <= 2(β + γ_k) + 2ε + (k+1)ε/2 <= η.

By `Σ v_l^2 = 1` the square of the left side is `Σ_(i,h) τ(ζ_ih^* E^k(e) ζ_ih)`. The mean over `k < K` is `Σ_(i,h) τ(ζ_ih^* z ζ_ih) <= η^2`. As `z^2 <= 4z`, `||L_z F||^2 = Σ τ(ζ_ih^* z^2 ζ_ih) <= 4η^2`. ∎

## 3. Such a rule cannot guess well there

**(3.1)** `τ(z)/4 <= ||L_z B|| + 8θ + 7c`.

*Proof.* All sums run over the indices `l, j, i, h` of four pieces. Put

    t^2 = Σ q_hl^2 q_ih^2 |z v_l v_j v_i v_h|^2.

*First, `t <= (1/2)||L_z B|| + 4θ`.* Fix `h` and put `G = zB_h`, a linear map. For a matrix `u`, `<u, v_l v_j v_i> = <u v_i v_j, v_l>`. The matrices `v_l/√a_l` are orthonormal, and `q_hl^2 a_l = a_h · a_h a_l/(a_h + a_l)^2 <= a_h/4`. So

    Σ_(l,j,i) q_hl^2 |<u, v_l v_j v_i>|^2 <= (a_h/4) Σ_(j,i) |u v_i v_j|^2 = (a_h/4)|u|^2.

Take `u = G^*f` and add up over an orthonormal basis of matrices `f`: `Σ_(l,j,i) q_hl^2 |zB_h(v_l v_j v_i)|^2 <= (a_h/4)|zB_h|^2`. The sum over `h` is at most `(1/4)||L_z B||^2`. By the definition of `θ`, the matrices `B_h(v_l v_j v_i) - q_ih v_l v_j v_i v_h` form a list of norm at most `θ`. Multiply it by `z`, with operator norm at most 4, and by the numbers `q_hl <= 1`. This gives the claim.

*Second, reading backwards.* Exchange the names `l` and `h`, and `j` and `i`: `t^2 = Σ q_lh^2 q_jl^2 |z v_h v_i v_j v_l|^2`, and `|z v_h v_i v_j v_l| = |v_l v_j v_i v_h z|`, the norm of the adjoint. Moving `z` past one factor of a product of full lists changes the list by at most `c`. So

    ( Σ q_lh^2 q_jl^2 |z v_l v_j v_i v_h|^2 )^(1/2) <= t + 4c.

As `q_hl + q_lh = 1` and all `q <= 1`, `q_jl q_ih <= q_hl q_ih + q_lh q_jl`. So by the triangle inequality, and moving `z` past two factors,

    ( Σ q_jl^2 q_ih^2 |v_l v_j z v_i v_h|^2 )^(1/2) <= 2t + 6c.

*Third, the left side is not small.* Put `R = Σ_(i,h) q_ih^2 v_i v_h^2 v_i`. The square of the left side is `τ(zRzR) = |z^(1/2) R z^(1/2)|^2 >= τ(zR)^2`. Put `r_ih = |z^(1/2) v_i v_h|^2 = τ(v_h v_i z v_i v_h)`. Then `τ(zR) = Σ q_ih^2 r_ih` and `Σ r_ih = τ(z)`. With `x = v_i v_h` we have `r_ih - r_hi = τ(x^*zx) - τ(xzx^*) = <x, zx - xz>`, so `Σ |r_ih - r_hi| <= 1 · 2c`. Since `q_ih^2 + q_hi^2 >= 1/2`,

    τ(zR) = (1/2) Σ (q_ih^2 r_ih + q_hi^2 r_hi) >= (1/2) Σ (q_ih^2 + q_hi^2) r_ih - c >= τ(z)/4 - c.

So `τ(z)/4 - c <= 2t + 6c <= ||L_z B|| + 8θ + 6c`. ∎

## 4. Conclusion

`||L_z B|| <= ||L_z F|| + 4||B - F|| <= 2η + 4β`. With (3.1), (2.1), `β, θ <= s` and `4(1+√2) + 12 < 22`,

    κ^2/4 <= τ(z)/4 <= 2η + 4β + 8θ + 7c <= 22 s + (K+4) ε + 42/√K.

For the stated `K` and `ε` the last two terms are at most `κ^2/12` each. So `22 s >= κ^2/12`, `s >= κ^2/264`, and `m_Y(H) - 1/2 = s^2/(2K+2) >= κ^4/(264^2 (2K+2)) = δ`. ∎
