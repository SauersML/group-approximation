---
rg: 2
id: two-neutral-directions-exclude-proper-actions-proof
kind: route
title: Four powers of conjugate elements whose polynomial displacements cancel
target: two-neutral-directions-exclude-proper-actions
requires: []
---
Suppose that the action is properly discontinuous. An element of infinite order then has no fixed point. We write `E^±(γ)` for the expanding and the contracting subspace of `A_γ`, and `F_y` for the fibre `{y} × R × R`, with coordinates `(x, z)`. `C, c > 0` are constants that may change.

## 0. The element `g`

*There is `g in Γ` such that `A_g` has no eigenvalue of absolute value `1` and `dim E^+(g) = dim E^-(g) = d/2`.* For `Sp_d(R)` every element without eigenvalue of absolute value `1` has this property, and a Zariski dense subgroup contains `R`-regular elements, whose eigenvalues are real, different in absolute value and, for generic choice, not `±1`. For `SL_d(R)` take an `R`-regular `b in Γ` with `|eigenvalues| = e^{l_1} > ... > e^{l_d}`, and `g = b^kub^{-k}u^{-1}` with generic `u in Γ` and large `k`. In every exterior power `Λ^iE` both `b^k` and `ub^{-k}u^{-1}` are proximal, and for generic `u` they are transversal. So the largest absolute value of an eigenvalue of `Λ^ig` is `e^{k(l_1+...+l_i) - k(l_d+...+l_{d-i+1}) + O(1)}`, and the logarithms of the absolute values of the eigenvalues of `g` are `k(l_i - l_{d+1-i}) + O(1)`. For large `k` these are positive for `i <= d/2` and negative for `i > d/2`.

For generic `t in L` we have `tE^+(g) ∩ E^+(g) = 0` and `tE^-(g) ∩ E^-(g) = 0`. (For `Sp_d(R)` these are Lagrangian subspaces, on which the group acts transitively.) As `Γ` is dense, such `t` exist in `Γ`.

## 1. Holonomy

Let `g` be as in section 0, or its inverse or a conjugate of it. Let `p = p_g` be its fixed point in `E`. Every element of `Γ` acts on fibres by maps `(x, z) ↦ (x + const, z + polynomial in x)`. In particular `g` acts on `F_p` by

`φ(x, z) = (x + s, z + P(x))`, `s = s(g)`, `P = P_g`.

Let `y in p + E^+(g)`. The points `y_i = g^{-i}y` converge exponentially fast to `p`. The maps `φ^m ∘ g^{-m}: F_y → F_p` converge for `m → ∞`: passing from `m` to `m+1` changes the map by composition with `φ^m(φ ∘ g^{-1}|_{F_{y_m}})φ^{-m}`. The map in the bracket differs from the identity by `O(e^{-cm})` in all coefficients, and conjugation with `φ^m` changes coefficients by a factor that is polynomial in `m`. The limit has the form `H_y(x, z) = (x + ρ, z + R(x))` with a polynomial `R`, depends Lipschitz continuously on `y` in compact sets, and is the identity for `y = p`. It satisfies

(1) `φ ∘ H_y = H_{gy} ∘ g`.

For `y in p + E^-(g)` we define `H_y` in the same way with `g^{-1}` instead of `g`, and (1) holds again.

Suppose `s != 0`. Let `S_g` be a polynomial with `S_g(x + s) - S_g(x) = P(x)`; it is unique up to a constant. The function `z - S_g(x)` on `F_p` is invariant under `φ`. For `y` in one of the two leaves `p + E^±(g)` let

`Ŝ_{g,y}(x) = S_g(x + ρ) - R(x)`, so that `ζ_{g,y} = z - Ŝ_{g,y}(x)` is the function `(z - S_g) ∘ H_y` on `F_y`.

By (1), `ζ_{g,gy} ∘ g = ζ_{g,y}`. In words: the curves `z = Ŝ_{g,y}(x) + const` in the fibres are carried to each other by `g`. This has three consequences.

(2) `Ŝ_{g^{-1},y} = Ŝ_{g,y}` up to a constant.

(3) For `t in Γ` and `g' = tgt^{-1}` we have `Ŝ_{g',ty}(x + f_t(y)) = Ŝ_{g,y}(x) + h_t(y,x)` up to a constant.

(4) Let `g_1, g_2` be conjugates of `g` and let `y` lie in a leaf of each. Put `M_{g_1,g_2;y} = Ŝ_{g_1,y} - Ŝ_{g_2,y}`. Then `M_{tg_1t^{-1},tg_2t^{-1};ty}(x + f_t(y)) = M_{g_1,g_2;y}(x)` up to a constant.

## 2. The case `s(g) = 0`

Then `g` acts on `F_p` by `(x, z) ↦ (x, z + P(x))`, and `P` has no real zero, since `g` has no fixed point. Take `t in Γ` with `tE^+(g) ∩ E^+(g) = 0` and `h = tg^{-1}t^{-1}`. The leaves `p_g + E^+(g)` and `p_h + E^-(h)`, with `E^-(h) = tE^+(g)`, meet in one point `q`. Fix `x = 0` over `q`. By section 1,

`g^{-m}(q, 0, z)` has bounded `y` and `x`, and third coordinate `z - mP(ρ) + O(1)`;

`h^{m'}(q, 0, z)` has bounded `y` and `x`, and third coordinate `z + m'P_h(ρ') + O(1)`.

The action of `h` on `F_{p_h}` is conjugate to that of `g^{-1}` on `F_{p_g}` by a map `(x, z) ↦ (x + c_0, z + polynomial in x)`, so `P_h(x) = -P(x - c_0)`. As `P` has constant sign, `P_h(ρ')` and `P(ρ)` have opposite signs. So there are sequences `m, m' → ∞` such that `mP(ρ) + m'P_h(ρ')` is bounded. With `z = mP(ρ)` we see that `h^{m'}g^m` maps a point of a fixed compact set to a point of a fixed compact set. These elements are different from each other: otherwise `h^{-j} = g^i` with `i, j >= 1`, and `tE^+(g) = E^+(g)`. This contradicts properness.

From now on `s = s(g) != 0`. Replacing `g` by `g^{-1}` we may assume `s > 0`. All conjugates of `g` have the same `s`.

## 3. The displacement polynomials are not constant

*Let `t in Γ`, `g' = tgt^{-1}`, `tE^+(g) ∩ E^+(g) = 0`, and let `q` be the common point of `p_g + E^+(g)` and `p_{g'} + E^+(g')`. Then `M_{g,g';q}` is not constant. The same holds with `E^-` instead of `E^+`.*

Suppose that it is constant. Put `x_m = ms` and `w_m = (q, x_m, Ŝ_{g,q}(x_m))`, so `ζ_{g,q}(w_m) = 0`. The point `g^{-m}w_m` lies over `g^{-m}q → p_g`, its `x`-coordinate is `x_m - ms + O(1) = O(1)`, and its value of `ζ_g` is `0`; so its `z`-coordinate is bounded. The point `g'^{-m}w_m` lies over `g'^{-m}q → p_{g'}`, its `x`-coordinate is bounded for the same reason, and its value of `ζ_{g'}` is `ζ_{g',q}(w_m) = M_{g,g';q}(x_m)`, a constant. So its `z`-coordinate is bounded as well. So the elements `g'^{-m}g^m` map points of a fixed compact set to points of a fixed compact set. They are different from each other: otherwise `g'^j = g^j` for some `j >= 1`, and `tE^+(g) = E^+(g)`. This contradicts properness. For `E^-` apply the statement to `g^{-1}` and use (2).

## 4. A chain of four elements

Choose `t, u in Γ` with `tE^+(g) ∩ E^+(g) = 0` and `uE^-(g) ∩ tE^-(g) = 0`, and put

`g_0 = g`, `g_1 = tgt^{-1}`, `g_2 = ugu^{-1}`, `g_3 = (ut^{-1})g(ut^{-1})^{-1}`, `p_j = p_{g_j}`.

There are unique points

`q_1 in (p_0 + E^+(g_0)) ∩ (p_1 + E^+(g_1))`, `q_2 in (p_1 + E^-(g_1)) ∩ (p_2 + E^-(g_2))`, `q_3 in (p_2 + E^+(g_2)) ∩ (p_3 + E^+(g_3))`.

For `q_3` note that `E^+(g_3) = ut^{-1}E^+(g)` and `E^+(g_2) = uE^+(g)` are transversal. Put

`M_1 = M_{g_0,g_1;q_1}`, `M_2 = M_{g_1,g_2;q_2}`, `M_3 = M_{g_2,g_3;q_3}`.

By section 3 and (4) the polynomials `M_1` and `M_2` are not constant. The element `θ = tu^{-1}` satisfies `θg_2θ^{-1} = g_1` and `θg_3θ^{-1} = g_0`, so `θq_3 = q_1`. By (4),

(5) `M_3(x) = -M_1(x + c') + const`.

For integers `m_0, ..., m_3 >= 1` consider `γ = g_3^{-m_3} g_2^{m_2} g_1^{-m_1} g_0^{m_0}`.

**The orbit in `E`.** *There are points `y_0, ..., y_4 in E` with `y_1 = g_0^{m_0}y_0`, `y_2 = g_1^{-m_1}y_1`, `y_3 = g_2^{m_2}y_2`, `y_4 = g_3^{-m_3}y_3`, and `|y_j - q_j| <= Ce^{-cM}` for `j = 1, 2, 3`, `|y_0 - p_0|, |y_4 - p_3| <= Ce^{-cM}`, where `M = min m_j`.* Let `h_j` be the `j`-th factor, `h_0 = g_0^{m_0}`, `h_1 = g_1^{-m_1}`, and so on, let `In_j` and `Out_j` be its contracting and its expanding subspace, and let `B_j` be its linear part. Write `y_j = p_j + a_j + B_j^{-1}b_j` with `a_j in In_j`, `b_j in Out_j`; then `y_{j+1} = p_j + B_ja_j + b_j`. The conditions for `j = 1, 2, 3` are

`p_{j-1} + B_{j-1}a_{j-1} + b_{j-1} = p_j + a_j + B_j^{-1}b_j`,

and we require `a_0 = 0`, `b_3 = 0`. Without the small terms `B_{j-1}a_{j-1}` and `B_j^{-1}b_j` this system has the unique solution `p_{j-1} + b_{j-1} = p_j + a_j = q_j`, because `Out_{j-1} ⊕ In_j = E`. The small terms are linear with norm `O(e^{-cM})`. So the full system has a unique solution close to this one.

**The orbit in the fibres.** Start in `F_{y_0}` at `(x_0, z_0)` with `|x_0| <= ϱ`, and let `(x_j, z_j)` be the coordinates of the image in `F_{y_j}`. Put

`n_1 = m_0`, `n_2 = m_0 - m_1`, `n_3 = m_0 - m_1 + m_2`, and assume `m_3 = n_3`.

Then, with constants `c_j` and with errors `ε` that satisfy `|ε| <= Ce^{-cM}(1 + max m_j)^C`, where `C` may depend on `ϱ`,

(6) `x_j = x_0 + sn_j + c_j + ε` for `j = 1, 2, 3`, and `x_4 = x_0 + c_4 + ε`;

(7) `z_4 - z_0 = Ŝ_{g_3,p_3}(x_4) - Ŝ_{g_0,p_0}(x_0) + M_1(x_1) + M_2(x_2) + M_3(x_3) + ε`.

To see this, consider the passage from `F_{y_j}` to `F_{y_{j+1}}` by `m = m_j` steps of `g_j^{±1}`. In the first half of the steps the orbit in `E` has distance at most `Ce^{-cm}` from the orbit of the point `p_j + a_j` of the leaf `p_j + In_j`, and in the second half from an orbit in the leaf `p_j + Out_j` that ends in `p_j + b_j`. In the middle both are `Ce^{-cm}`-close to `p_j`. (Here `c` is smaller than before.) The fibre maps along the orbit are compositions of at most `m` maps `(x, z) ↦ (x + const, z + polynomial)` of bounded degree, and a change of `O(e^{-cm})` in their coefficients changes the composition by `O(e^{-cm}m^C)`. So up to an error `ε` we may compute with the two leaf orbits. By section 1 the function `ζ_{g_j}` is constant along each of them, and near `p_j` the functions `Ŝ_{g_j,y}` of both leaves differ from `S_{g_j}` by `O(e^{-cm})` in the coefficients. The starting point `p_j + a_j` and the end point `p_j + b_j` are `Ce^{-cM}`-close to `q_j` and `q_{j+1}`, and `Ŝ_{g_j,y}` is Lipschitz continuous in `y`; so this change also goes into `ε`. So

`z_{j+1} - Ŝ_{g_j,q_{j+1}}(x_{j+1}) = z_j - Ŝ_{g_j,q_j}(x_j) + ε` (with `q_0 = p_0`, `q_4 = p_3`),

and `x_{j+1} = x_j ± m_js + const + ε`. Summation over `j = 0, ..., 3` gives (6) and (7).

## 5. Cancellation

Let `k_1, k_2 >= 1` be the degrees and `μ_1, μ_2 != 0` the leading coefficients of `M_1` and `M_2`. Choose `a, b > 0`, `a != b`, with

(8) `μ_1s^{k_1}(a^{k_1} - b^{k_1}) + μ_2(-s)^{k_2} = 0`.

This is possible: `a^{k_1} - b^{k_1}` takes every nonzero real value. For large `T` put

`n_1 = ⌊aT^{1/k_1}⌋`, `n_3 = ⌊bT^{1/k_1}⌋`, `n_2 = -⌊T^{1/k_2}⌋`,

`m_0 = n_1`, `m_1 = n_1 - n_2`, `m_2 = n_3 - n_2`, `m_3 = n_3`.

All `m_j` are positive, and they lie between `cT^c` and `CT^C`. So the errors `ε` in (6) and (7) tend to `0` for `T → ∞`, uniformly for `|x_0| <= ϱ`. Let `G_T(x_0) = z_4 - z_0`, a continuous function of `x_0`. By (5) it is, up to terms that are bounded for `|x_0| <= ϱ`,

`M_1(x_0 + sn_1 + c_1) - M_1(x_0 + sn_3 + c'_3) + M_2(x_0 + sn_2 + c_2)`.

Let `k = max(k_1, k_2)`. By (8) the terms of order `T` cancel, and rounding costs `O(T^{1-1/k})`.

*`k = 1`.* Then `G_T(0)` is bounded.

*`k >= 2`.* Then

`G_T(x_0) = T^{1-1/k}(β_T + σx_0 + o(1))`, uniformly for `|x_0| <= ϱ`,

with numbers `β_T` that stay bounded, independently of `ϱ`, and a constant `σ`. The constant `σ` collects the terms with `k_i = k`:

* `k_1 > k_2`: `σ = k_1μ_1s^{k_1-1}(a^{k_1-1} - b^{k_1-1}) != 0`, because `k_1 >= 2`;
* `k_2 > k_1`: `σ = k_2μ_2(-s)^{k_2-1} != 0`;
* `k_1 = k_2 = k`: `σ = k[μ_1s^{k-1}(a^{k-1} - b^{k-1}) + μ_2(-s)^{k-1}] = kμ_1s^{k-1}[(a^{k-1} - b^{k-1}) + (a^k - b^k)]` by (8), and both brackets have the sign of `a - b`; so `σ != 0`.

Choose `ϱ` larger than `1 + sup_T |β_T|/|σ|`. By the intermediate value theorem `G_T` has a zero `x_0 = x_0(T)` with `|x_0| <= ϱ` for all large `T`.

In both cases we have found points `(y_0, x_0, 0)` in a fixed compact set whose images `γ_T(y_0, x_0, 0) = (y_4, x_4, z_4)` lie in a fixed compact set. The elements `γ_T` form an infinite set, because their linear parts on `E` are unbounded: take a unit vector `v in Out_0`. As `Out_{j-1} ∩ In_j = 0` for `j = 1, 2, 3`, the vector `B_0^{-1}v` is mapped by `B_3B_2B_1B_0` to a vector whose length tends to infinity, while `|B_0^{-1}v|` tends to `0`. This contradicts properness. ∎
