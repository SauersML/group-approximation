---
rg: 2
id: neutral-line-bundles-exclude-proper-actions-proof
kind: route
title: An element and a conjugate of its inverse move a point out and back again
target: neutral-line-bundles-exclude-proper-actions
requires: []
---
**One element.** Let `g in Γ` be such that `λ(g)` has no eigenvalue of absolute value `1`. Then `g` has exactly one fixed point `p_g` in `Y`. On the fibre over `p_g` it commutes with the simply transitive action `ψ`, so it acts there as `ψ_τ` with a number `τ = τ(g)`.

Choose a smooth section `σ: Y → X` and write points of `X` as `ψ_rσ(y)`; we call `r` the height. As `g^{-1}` commutes with `ψ`, there is a smooth function `f` on `Y` with

`g^{-1}ψ_rσ(y) = ψ_{r+f(y)}σ(g^{-1}y)`, `f(p_g) = -τ`.

(a) *Let `q in p_g + E^+(g)` and let `x` be a point over `q`. There is a compact set `C` such that `g^{-m}x in ψ_{-mτ}C` for all `m >= 0`.* The points `q_i = g^{-i}q` converge to `p_g` exponentially fast. The function `f` is Lipschitz on compact sets, so `Σ_i |f(q_i) + τ| < ∞`. The height of `g^{-m}x` is the height of `x` plus `Σ_{i<m} f(q_i)`, which differs from `-mτ` by a bounded amount, and the points `q_m` stay in a compact set.

(b) *Let `h in Γ` be such that `λ(h)` has no eigenvalue of absolute value `1`, let `q in p_h + E^-(h)` and let `x` be a point over `q`. There is a compact set `C'` with `h^mx in ψ_{mτ(h)}C'` for all `m >= 0`.* This is (a) for `h^{-1}`, because `E^+(h^{-1}) = E^-(h)` and `τ(h^{-1}) = -τ(h)`.

**Two elements.** Let `g, t` be as in the statement and `h = tg^{-1}t^{-1}`. Then `p_h = tp_g` and `E^-(h) = λ(t)E^+(g)`. As `t` commutes with `ψ`, we have `τ(h) = τ(g^{-1}) = -τ(g)`. Put `τ = τ(g)`.

Since `E^+(g) + E^-(h) = E`, the affine subspaces `p_g + E^+(g)` and `p_h + E^-(h)` of `Y` have a common point `q`. Let `x` be a point over `q` and `x_m = ψ_{mτ}x`. By (a) and (b), and because `ψ` commutes with `Γ`,

`g^{-m}x_m = ψ_{mτ}g^{-m}x in C`, `h^mx_m = ψ_{mτ}h^mx in ψ_{mτ}ψ_{-mτ}C' = C'`.

So `h^mg^m` maps the point `g^{-m}x_m` of `C` to a point of `C'`, for every `m >= 0`.

If the action were properly discontinuous, the set of all `h^mg^m` would be finite. Then `h^mg^m = h^ng^n` for some `m > n`, so with `j = m - n >= 1` we get `h^j = g^{-j}`, that is, `tg^{-j}t^{-1} = g^{-j}`. So `λ(t)` commutes with `λ(g)^j` and maps `E^+(g)` to itself, against the assumption. ∎

**The example.** The group of all these maps commutes with the translations of `r`. By part 6 of [[algebraic-crystallographic-actions-known-tools]] (a well-known fact) there is `g in Γ` whose linear part is `R`-regular with no eigenvalue `±1`. Replacing `g` by `g^{-1}` if necessary, `dim E^+(g) >= d/2`; and `E^+(g) != E` because `det λ(g) = 1`. The matrices `s in SL_d(R)` with `E^+(g) + sE^+(g) = E` form a nonempty Zariski open set, so some `t in Γ` has such a linear part. Then also `λ(t)E^+(g) != E^+(g)`.
