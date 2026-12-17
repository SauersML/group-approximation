---
rg: 2
id: stars-of-spaces-of-width-one-keep-width-one-proof
kind: route
title: "Duality turns the forms into one inequality; for a star it follows from the equation for the largest eigenvalue of an arrow matrix"
target: stars-of-spaces-of-width-one-keep-width-one
requires: []
---

Notation as in the claim.

## What (F) means

*(F) gives the forms.* Fix a unit vector `z` and finitely many points of `V`. We look for a form `N` with `k(y) - |y|^2 + <y,z>^2 <= N(y) <= k(y) + |y|^2 - <y,z>^2`. By duality there is none only if there are `p_i, q_j >= 0` with `sum p_i y_i y_i = sum q_j y'_j y'_j = A` and

    sum p_i k(y_i) - sum q_j k(y'_j) > 2 (tr A - A(z,z)) >= 2 (tr A - |A|),

against (F). Count forms that agree on `V` as one. Then the forms that satisfy the condition for a large enough finite set of points are a compact set, so there is one form for all points of `V`.

*Width 1 on all of `E` gives (F).* Let `z` be a unit eigenvector of `A` for the eigenvalue `|A|`. The terms with `N_z` cancel, and the left side of (F) is at most `sum p_i (|y_i|^2 - <y_i,z>^2) + sum q_j (|y'_j|^2 - <y'_j,z>^2) = 2 (tr A - |A|)`.

## Lemma 1

For a form `B >= 0` on `E_i` let `l_i(B)` be the largest and `u_i(B)` the smallest value of `sum p k_i(y)` over all ways to write `B = sum p yy`. By (F) for `k_i`, `l_i(B) - u_i(B) <= 2 (tr B - |B|)`.

*Splitting.* Let `A` be written in two ways as in (F). Collect the terms in `E_i`: `A = sum B_i = sum B'_i` with `B_i, B'_i >= 0` on `E_i`. The blocks of `B_i` and `B'_i` agree, except for the entry at `xx`, since only `E_i` contributes to the others. So `B'_i = B_i + e_i xx` with `sum e_i = 0`. Let `C_i` be the larger of the two. As `k_i(x) = 0`, adding multiples of `xx` costs nothing: `l_i(B_i) <= l_i(C_i)` and `u_i(B'_i) >= u_i(C_i)`. So the left side of (F) is at most `2 sum (tr C_i - |C_i|)`. Let `e` be the sum of the positive `e_i`. Then `sum tr C_i = tr A + e`, and it remains to show

    |A| + e <= sum |C_i|.

*The eigenvalues.* `A` has the entry `A_xx`, blocks `A_i` on `V_i`, vectors `s_i` in `V_i` that join `x` to `V_i`, and nothing between `V_i` and `V_j`. Put `g_i(m) = <(m - A_i)^(-1) s_i, s_i>`; it falls when `m` grows. For general blocks the largest eigenvalue `m = |A|` and `m_i = |C_i|` satisfy

    m = A_xx + sum g_i(m),     m_i = (C_i)_xx + g_i(m_i).

`A - B_i` and `A - B'_i` are at least 0, so `A - C_i >= 0` and `m_i <= m`. Since `sum (C_i)_xx = A_xx + e`,

    m + e = sum (C_i)_xx + sum g_i(m) <= sum (C_i)_xx + sum g_i(m_i) = sum m_i.

For special blocks use continuity. QED

## Lemma 2

Take a relation as in (F) in which `z` has the weight `p` on the left and `q` on the right. The forms `yy` with `y` in `V` have no block between `V_1` and `V_2`, and `zz` has the block `v_1 (x) v_2`, which is not 0. So `p = q`, and `k(z)` drops out. By Lemma 1 the left side is at most `2 (tr A' - |A'|)` with `A' = A - p zz`. The function `A -> tr A - |A|` is superadditive and at least 0 on forms `>= 0`, so this is at most `2 (tr A - |A|)`. For several points with linearly independent products the weights agree one by one in the same way. QED
