---
rg: 2
id: kazhdan-groups-have-compact-image-in-u-of-r-proof
kind: route
title: "Almost invariant Hilbert-Schmidt operators from the finite-dimensional subalgebras of R"
target: kazhdan-groups-have-compact-image-in-u-of-r
requires: []
---
This is the proof of Lemma 10.5 in <https://hexagonmath.org/abs/2612.01568v1>, in our words.

Write `R` as the closure of an increasing union of full matrix algebras `M_1 ⊂ M_2 ⊂ ...` that contain the unit of `R`, and let `r_n` be the vector space dimension of `M_n`. Let `p_n` be the projection of `L^2(R)` onto `M_n`, and `ξ_n = r_n^(-1/2) p_n`, a unit vector in the Hilbert space `HS` of Hilbert–Schmidt operators on `L^2(R)`. For `x` in `R` let `L_x` be left multiplication by `x`.

1. **`|L_x ξ_n| = |ξ_n L_x| = |x|_2`.** `M_n` has an orthonormal basis for `τ` that consists of unitaries `b`. So `|L_x p_n|^2 = Σ_b τ(b* x* x b) = r_n |x|_2^2`. The other equation follows by taking adjoints, since `|x*|_2 = |x|_2`.
2. **`|L_x ξ_n - ξ_n L_x| → 0` for every `x` in `R`.** If `x` is in some `M_k`, then `L_x` commutes with `p_n` for `n ≥ k`. The general case follows by approximation in the 2-norm, because by 1 the left side changes by at most `2|x - y|_2` when `x` is replaced by `y`.
3. **Property (T).** `g` in `Ξ` acts on `HS` by `T ↦ L_(π(g)) T L_(π(g))*`. This is a unitary representation, and by 2 the unit vectors `ξ_n` are asymptotically invariant under each `g`. By property (T) there are invariant operators `η_n` in `HS` with `|ξ_n - η_n| → 0`. Invariant means that `η_n` commutes with every `L_(π(g))`.
4. **For fixed `n` the set of all `L_(π(g)) η_n` is relatively compact in `HS`.** Let `e` be a spectral projection of `η_n η_n*` for an interval `[t, ∞)` with `t > 0`. It has finite rank and commutes with every `L_(π(g))`. So the operators `L_(π(g)) e` are unitaries of a finite-dimensional space, and the set of all `L_(π(g)) e η_n` is relatively compact. For `t → 0` the operators `e η_n` converge to `η_n` in `HS`, and the error in `L_(π(g)) e η_n` is the same for all `g`.
5. **End.** By 1, `|π(g) - π(h)|_2 = |L_(π(g)) ξ_n - L_(π(h)) ξ_n|`, and this differs from `|L_(π(g)) η_n - L_(π(h)) η_n|` by at most `2|ξ_n - η_n|`. For `ε > 0` choose `n` with `|ξ_n - η_n| < ε`. By 4 finitely many `L_(π(h)) η_n` are `ε`-dense in the orbit. So the corresponding `π(h)` are `3ε`-dense in `π(Ξ)`. Hence `π(Ξ)` is totally bounded. `U(R)` is complete in the 2-norm, since the unit ball of `R` is complete in it and products and adjoints are continuous there. So the closure is compact. ∎
