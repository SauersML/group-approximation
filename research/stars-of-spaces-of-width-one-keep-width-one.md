---
rg: 2
id: stars-of-spaces-of-width-one-keep-width-one
kind: claim
title: "If several spaces of width one meet in a line, then every point of their sum sees them as if they were part of one space of width one"
---

**In plain words.** To first order, a norm that is pinned between two quadratic forms at each point is a function `k` that stays close to a quadratic form as seen from every point. Glue several such spaces along a common line. Does the whole still look good from each point of the sum? It does, with the same constant, however many spaces are glued.

**Setting.** `E` is a finite-dimensional Euclidean space, `V` a subset with `RV = V`, and `k` a function on `V` with `k(ry) = r^2 k(y)`. `yy` stands for the form `z -> <y,z>^2`, and for a form `A >= 0` let `|A|` be its largest eigenvalue. Consider the condition

    (F)   sum p_i k(y_i) - sum q_j k(y'_j) <= 2 (tr A - |A|)
          whenever  A = sum p_i y_i y_i = sum q_j y'_j y'_j,  with y_i, y'_j in V and p_i, q_j >= 0.

If `V = E`, then (F) says that `k` has *width 1*: for every unit vector `z` there is a quadratic form `N_z` with `|k(y) - N_z(y)| <= |y|^2 - <y,z>^2` for all `y`. If `V` is smaller, (F) still gives such a form for every unit vector `z` of `E`, for all `y` in `V`.

**Lemma 1.** Let `E = Rx + V_1 + ... + V_m` be an orthogonal sum, and let `k_i` have width 1 on `E_i = Rx + V_i`, with `k_i(x) = 0`. Then the function that is `k_i` on `E_i` satisfies (F) on the union `V` of the `E_i`.

**Lemma 2.** Let `m = 2` and `z = cx + v_1 + v_2` with `v_1` and `v_2` not 0. Then (F) holds on `V` together with the line of `z`, for every value `k(z)`. The same is true for several points `z` whose products `v_1 (x) v_2` are linearly independent.

**What it does not say.** All this is first order only. Lemma 2 allows any value at one new point, or at several with independent products. It does not say that all points can get values together.

**What is open.** To choose the values `k(z)` for all points `z` at once. This is the first-order form of the step (Ext) in Attempt 12 on `separable-transitive-banach-space-is-hilbert`. By Lemma 2 an obstruction needs at least `dim V_1 * dim V_2 + 1` new points, or it comes from forms `N_z` that are not bounded.

**Status.** Proved by hand by an AI agent on 17 December 2026, read step by step by another one. No human expert has read it. No search for earlier work was made; we do not call it new.
