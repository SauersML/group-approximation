---
rg: 2
id: leaving-one-room-out-forces-commuting-proof
kind: route
title: "Least-squares prediction splits a cost of one between the two sides, and a hidden move that costs nothing forces commutation"
target: leaving-one-room-out-forces-commuting
requires: []
---

This is the argument of the sections "Predict the product" and "Why hiding a move must cost something" of `research/artifacts/two-tapes-illustrated/ideal.tex`, written out for the statement in the claim. Conventions are those of the claim. `L_x` and `R_x` are left and right multiplication by `x` on `M`,
and `|Phi|` is the Hilbert-Schmidt norm of a linear map between sums of copies of `M`. Multiplying a list by a full list, on either side, preserves its norm.

## 1. The score

Let `X` be symmetric and full. Its covariance commutes with the conjugate linear map `x -> x*`, so `X` has a representative `(v_h)` with `v_h` Hermitian and pairwise orthogonal, `|v_h|^2 = a_h > 0`, `sum a_h = 1`. For a list `D = (d_i)` put

    m_X(D) = min over linear F = (F_h), F_h : M -> M,  of  sum_{i,h} |d_i v_h - F_h(d_i)|^2 + sum_h a_h |F_h|^2.

- **(1.1)** The first sum is an affine function of the covariance of `D`. So `m_X(D)` depends only on this covariance and is concave in it. A change of the orthogonal family `(v_h)` within the eigenspaces of the covariance of `X` changes `F` by an isometry of the outputs, so the score does not depend on this choice.
- **(1.2)** If `D` has orthogonal members of squared lengths `b_i > 0`, minimize for each pair separately. The minimizer is `F_h(d_i) = b_i/(a_h+b_i) d_i v_h`, and `F_h = 0` on the orthogonal complement of the `d_i`. So `m_X(D) = sum_{i,h} a_h/(a_h+b_i) |d_i v_h|^2`.
- **(1.3) Reciprocity.** If `D` is also symmetric and full, take the `d_i` Hermitian. Then `|v_h d_i| = |d_i v_h|`, and `m_X(D) + m_D(X) = sum |d_i v_h|^2 = 1`. In particular `m_X(X) = 1/2`. Hence, for such `D`, the score `m_X(D)` depends only on the covariance of `X` and is convex in it.
- **(1.4)** `m_{pX}(pD) = m_X(D)` for a *-automorphism `p`.
- **(1.5) Stability.** `|m_X(D) - m_X(D')| <= 2|D - D'|` if `|D|, |D'| <= 1`. *Proof.* Let `R = (R_{v_h})_h`, an isometry because `sum v_h v_h* = 1`. Let `A_0` multiply the `h`-th output by `a_h`, let `C_D` be the covariance of `D`, let `F` be the minimizer, `G = R - F` and
  `P = G*G`. The normal equation is `G C_D = A_0 F`. It has a unique solution, and this depends smoothly on `D`. View `D` as a map from coordinates to `M`, so `C_D = DD*`. Then `PD = R*GD - F*GD`, and `<PD, F*GD> = Tr(P F* A_0 F) >= 0`. So `|PD|^2 <= Re<PD, R*GD> <= |PD| |GD|`,
  and `|GD| <= |RD| = |D|` by comparison with `F = 0`. So `|PD| <= 1`. Along the segment from `D` to `D'` the derivative of the minimum is `2 Re<GD, G D_dot> = 2 Re<PD, D_dot>`, since the minimizer contributes nothing.

## 2. Picking a side

By (1.5) the score is continuous in `D`, uniformly in `X`, and by (1.3) it is continuous in `X`, uniformly in `D`. (Lists whose covariances are close have representatives that are close.) So `m_X(D)` is jointly continuous on `K_1 x K_2`, convex in `X` and concave in `D`. By von Neumann's minimax theorem, `min_X max_D m_X(D) = max_D min_X m_X(D)`. If this number is at most `1/2`, there is `X` in `K_1` with `m_X(D) <= 1/2` for all `D` in `K_2`. Otherwise there is `D` in `K_2`
with `m_X(D) > 1/2` for all `X` in `K_1`, so `m_D(X) < 1/2` for all `X` in `K_1`. So for one side, which we fix and drop from the notation, there is `X` in `K` with `m_X(D) <= 1/2` for all `D` in the other set.

## 3. Hiding the move

Let `Y` be the mixture of `p_1 X, ..., p_n X` with equal weights, and

    D_* = mixture of Y, Y^2, Y^3, YQY with weights 1/4.

Both are symmetric (taking adjoints reverses a product) and full. Below, lists are changed to other representatives with the same covariance where needed; by Section 1 this does not change a score. For given `i` let `Y'` be the mixture of the `p_j X` with `j != i`, and `D'` the list `D_*` with `Y` replaced by `Y'`. Aligned with `Y`, `|Y - Y'|^2 = 2 - 2 sqrt(1 - 1/n) <= 2/n`, so `|D_* - D'| <= 3 sqrt(2/n)`. By (b), `p_i^{-1} D'` is within `r` of a list `D''` in the other set, and
`m_X(D'') <= 1/2`. By (1.4) and (1.5), `m_{p_i X}(D_*) = m_X(p_i^{-1} D_*) <= 1/2 + t` with `t = 6 sqrt(2/n) + 2r`. By convexity in the first covariance, `m_Y(D_*) <= 1/2 + t`.

## 4. A sum of squares

From now on `v_h`, `a_h`, `R`, `A_0` belong to `Y`. Then `D_* = ZY`, where `Z = (z_k)` is the mixture of `1, Y, Y^2, YQ` with weights `1/4`. `Z` is full. Let `F` and `T` be the minimizers for `m_Y(Y)` and `m_Y(D_*)`. Then

    m_Y(D_*) - 1/2 = sum_k ( |J_k Y|^2 + |A_0^{1/2} J_k|^2 ),   J_k = T L_{z_k} - L_{z_k} F,

where `J_k Y` is the list of all `J_k(v_i)`. *Proof.* For fixed `k` and a linear map `G`, let `c_k(G) = sum_i |z_k R v_i - G v_i|^2 + |A_0^{1/2} G|^2`. Since `R` commutes with left multiplication and `sum L_{z_k} L_{z_k}* = 1`, `m_Y(D_*) = sum_k c_k(T L_{z_k})`. The normal equation of `c_k` is solved by `L_{z_k} F`,
because left multiplications commute with `R` and `A_0`. Since `sum L_{z_k}* L_{z_k} = 1`, `sum_k c_k(L_{z_k} F) = m_Y(Y) = 1/2`. Now complete the square in each `c_k`. QED

So the right side is at most `t`.

## 5. The two unitaries

Write `U ~ W` if the norm of the difference, summed over all free indices, is at most a universal function of `t` and `r` that tends to 0 with them. Hats mean composition with `A_0^{1/2}`. Let `K = HB - BH` and `C = K*K`, so `C` has operator norm at most 4.

**The penalty terms.** Taking `z = 1`, `z = v_l B`, `z = v_l` in Section 4 gives `T^ ~ F^` and

    L_{v_l} L_B F^  ~  T^ L_{v_l} L_B  ~  L_{v_l} F^ L_B      (summed over l).

Since `sum v_l* v_l = 1`, `L_B F^ ~ F^ L_B`. By (1.2), `F^` sends the unit vector `v_i/sqrt(a_i)` to the family over `h` of `sqrt(a_i a_h)/(a_i+a_h) v_i v_h`, and it vanishes on the complement of these vectors. The coefficients are at most `1/2`. By (a), `|[H,Y]| <= r`, so `|[H,Y^2]| <= 2r`, and therefore
`L_H F^ ~ R_H F^`. Composing with the unitary `L_B` on the input side, `L_H F^ L_B ~ R_H F^ L_B`. Hence `L_H L_B F^ ~ R_H L_B F^ = L_B R_H F^ ~ L_B L_H F^`, that is, `L_K F^ ~ 0`. So `L_C F^ ~ 0` and `L_C T^ ~ 0`.

By (a), `[H,Y]` and `[B,Y]` are small, and so are `[H*,Y]` and `[B*,Y]`, since `[H*,y] = -H*[H,y]H*`. So `[C,Y^2] ~ 0`.

**The missing part.** Let `b_{ih} = a_i/(a_i+a_h)` and `W_{ih} = F_h(v_i) = b_{ih} v_i v_h`. Then `b_{ih} + b_{hi} = 1` and

    (5.1)   v_i v_h = W_{ih} + W_{hi}*.

Also `sum W_{ih} W_{ih}* <= 1`. The data terms for `z = v_l v_j`, multiplied by `C`, give, summed over `l,j,i,h`,

    C T_h(v_l v_j v_i)  ~  C v_l v_j W_{ih}  ~  v_l v_j C W_{ih}.

We multiply by `b_{hl}` and show that the left side becomes small. Let `Phi_h = L_C T_h`, let `y` run over an orthonormal basis of `M`, and `w = Phi_h* y`. Then `<v_l v_j v_i, w> = <v_l, w v_i v_j>`. Since `a_l b_{hl}^2 <= a_h/4`, Bessel's inequality for the orthonormal vectors `v_l/sqrt(a_l)` gives

    sum_{l,j,i} b_{hl}^2 |<v_l v_j v_i, w>|^2  <=  (a_h/4) sum_{i,j} |w v_i v_j|^2  =  (a_h/4) |w|^2.

Summing over `y` and `h` gives at most `|L_C T^|^2/4`, which is small. So `b_{hl} v_l v_j C W_{ih} ~ 0`. Multiply by `b_{jl} <= 1`: since `W_{jl}* = b_{jl} v_l v_j`,

    b_{hl} W_{jl}* C W_{ih} ~ 0,   and, exchanging (j,l) with (i,h) and taking adjoints,   b_{lh} W_{jl}* C W_{ih} ~ 0.

Add the two: `W_{jl}* C W_{ih} ~ 0`. Let `P = sum K W_{ih} W_{ih}* K*`. Then

    ( sum |K W_{ih}|^2 )^2 = tau(P)^2 <= tau(P^2) = sum |W_{jl}* C W_{ih}|^2,

so `KW ~ 0` and `CW ~ 0`. Since `[C,Y^2] ~ 0` and `b_{hi} <= 1`, `C W_{hi}* ~ W_{hi}* C = (C W_{hi})* ~ 0`. By (5.1), `C Y^2 ~ 0`. Since `Y^2` is full, `|C| ~ 0`, and `|K|^2 = tau(C) <= |C|`.

So `|K|` is at most a universal function of `t` and `r` that tends to 0 with them, and `t` tends to 0 as `n` grows and `r` tends to 0. Choose `n` and then `r` such that this function is below `e`. QED
