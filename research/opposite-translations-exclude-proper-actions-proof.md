---
rg: 2
id: opposite-translations-exclude-proper-actions-proof
kind: route
title: Follow one element out and the other one back along a curve of slowly moving points
target: opposite-translations-exclude-proper-actions
requires: []
---
`C, c` denote positive constants that may change from line to line. They depend on `g`, `h` and the choices below, but not on `m`, `m'`, `i`, `x`. We write `w_{<j} = (w_1, ..., w_{j-1})`, and `pr^±` for the projections of `M_j` to `A_j^±(g)` along the other summands.

## 1. The slow set of a good element

Let `g` be good. We construct a set `W^+(g)` of points whose orbit under `g^{-1}` grows at most polynomially.

On `M_j` the map `g^{-1}` acts by `w_j ↦ λ^{-1}w_j + f̃(w_{<j})` with `λ = λ_j(g)` and a polynomial map `f̃ = f̃_j`. We define `W^+(g)` by the equations

`pr^-(w_j) = κ_j(w_{<j})`, `j = 1, ..., r`, with `κ_j(w_{<j}) = - Σ_{i>=0} λ^{i+1} pr^- f̃(g^{-i}w_{<j})`.

Here `κ_j` is defined on the points `w_{<j}` that satisfy the first `j-1` equations. By induction on `j` we see for points `w` of `W^+(g)`:

* the series converges, because `λ` contracts `A_j^-(g)` and `|g^{-i}w_{<j}| <= C(1 + |w_{<j}| + i)^C`; `κ_j` is continuous, and `|κ_j(w_{<j})| <= C(1 + |w_{<j}|)^C`;
* `W^+(g)` is invariant under `g^{-1}`, since `κ_j(g^{-1}w_{<j}) = λ^{-1}κ_j(w_{<j}) + pr^-f̃(w_{<j})`;
* `|g^{-i}w_{<j+1}| <= C(1 + |w_{<j+1}| + i)^C`: the component in `A_j^-(g)` is given by `κ_j`, the component in `A_j^+(g)` is contracted by `λ^{-1}` and gets polynomially bounded increments, and for `j = o` the neutral coordinate gets polynomially bounded increments.

For `j <= o` more is true. The points `g^{-i}w_{<o}` converge exponentially fast to the fixed point `p` of `g` in `M_1 × ... × M_{o-1}`. (For `j < o` the component of `g^{-i}w` in `A_j^-(g)` is `-Σ_l λ^{l+1}pr^-f̃(g^{-i-l}w_{<j})`, and the points `g^{-i-l}w_{<j}` converge exponentially fast by induction; the component in `A_j^+(g)` satisfies a contracting recursion with exponentially converging increments.) So for the coefficient `ν` of `n_g` in the coordinate `w_o` we get

(1) `ν(g^{-i}w) = ν(w) - iτ(g) + O(1)`, where the bound depends only on `w_{<o}`.

For `h` we use the same construction for `h^{-1}`: `W^-(h)` is the set of points given by `pr^{+}_h(w_j) = κ'_j(w_{<j})`, where `pr^+_h` projects to `A_j^+(h)`. The orbit of its points under `h^i`, `i >= 0`, grows at most polynomially, and the coefficient `ν'` of `n_h` satisfies `ν'(h^iw) = ν'(w) + iτ(h) + O(1)`.

## 2. A curve in the intersection

For every `x in R` we choose a point `w(x) in W^+(g) ∩ W^-(h)`, coordinate by coordinate. In `M_j`, `j != o`, the two conditions on `w_j` for given `w_{<j}` describe two affine subspaces with directions `A_j^+(g)` and `A_j^-(h)`. By (a) they meet, and we choose a common point by a fixed linear formula in `κ_j` and `κ'_j`. In `M_o` the directions are `A_o^+(g) ⊕ Rn_g` and `A_o^-(h) ⊕ Rn_h`. By (b) both contain `n`, and their sum is `M_o`. So there is a common point `z`, and we take `w_o(x) = z + xn`.

The coordinates `w_j(x)` with `j < o` do not depend on `x`, and `|w(x)| <= C(1 + |x|)^C`. By (b), `ν(w(x)) = x + const` and `ν'(w(x)) = x + const`.

## 3. The orbit of `w(x)` for `x = mτ(g) + O(1)`

Let `m >= 0` and `|x - mτ(g)| <= C`. We claim

(2) `|(g^{-i}w(x))_j| <= C(1 + m - i)^C` for `0 <= i <= m` and all `j`.

For `j < o` the left side is bounded. For `j = o` the component in `A_o^-(g)` is `κ_o` of a bounded sequence. The neutral coordinate is `(m-i)τ(g) + O(1)` by (1). The component in `A_o^+(g)` is at most `C e^{-ci}(1+m) + C`, and `e^{-ci}(1+m) <= e^{-ci}(1+i)(1+m-i) <= C(1+m-i)`. For `j > o` we use induction. The component in `A_j^-(g)` is `κ_j` of a point that satisfies (2). The component in `A_j^+(g)` is at most

`C e^{-ci}(1+m)^C + C Σ_{l=1}^{i} e^{-cl}(1 + m - i + l)^C <= C(1+m-i)^C`.

This proves (2). For `i = m` it says that `g^{-m}w(x)` stays in a compact set `K` that does not depend on `m`. In the same way `h^{m'}w(x)` stays in a compact set `K'` if `|x + m'τ(h)| <= C`.

## 4. End of the proof of Statement 1

By (c) there are sequences `m_1 < m_2 < ...` and `m'_1 < m'_2 < ...` such that `m_kτ(g) + m'_kτ(h)` is bounded. Put `x_k = m_kτ(g)`. By section 3 the element `h^{m'_k}g^{m_k}` maps the point `g^{-m_k}w(x_k)` of `K` to a point of `K'`. If the action were properly discontinuous, these elements would form a finite set. Then `h^{m'_k}g^{m_k} = h^{m'_l}g^{m_l}` for some `k < l`, so `h^{-j} = g^{i}` with `j = m'_l - m'_k >= 1` and `i = m_l - m_k >= 1`, against (d). ∎

## 5. Proof of Statement 2

Suppose the action is properly discontinuous. `g` is good with `n_g = 1`. It has infinite order, because some `A_j^+(g)` is not `0`. (Otherwise `λ_j(t)A_j^+(g) = A_j^+(g)` for all `j`.) If `τ(g) = 0`, then `g` fixes a point of `M_1 × ... × M_o`, and also a point of `X`, since for `j > o` the affine map over a fixed point has exactly one fixed point. This is impossible. So `τ(g) != 0`.

Let `h = tg^{-1}t^{-1}`. It is good, and `A_j^-(h) = λ_j(t)A_j^+(g)`; this gives (a). Condition (b) holds with `n = 1`. The map `t` carries the fixed point of `g` in `M_1 × ... × M_{o-1}` to the fixed point of `h`, and it maps the fibres `M_o = R` over these points by a translation. So `τ(h) = τ(g^{-1}) = -τ(g)`, which gives (c). If `g^i = h^{-j}` with `i, j >= 1`, then `A_l^+(g) = A_l^+(h^{-1}) = λ_l(t)A_l^+(g)` for all `l`, against the assumption. This gives (d), and Statement 1 applies. ∎
