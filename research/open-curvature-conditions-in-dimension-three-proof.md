---
rg: 2
id: open-curvature-conditions-in-dimension-three-proof
kind: route
title: Proof that in dimension three every open curvature condition holds on all orientable hyperbolic manifolds or on all orientable spherical ones
target: open-curvature-conditions-in-dimension-three
requires: []
---
Written by an AI agent on 17 December 2026.

`N` is a closed oriented 3-manifold with a metric `h`. For a unit vector `ν` let `S_h(ν,ν)` be the sectional curvature of the plane `ν^⊥`. This is a quadratic form on each tangent space (it is minus the Einstein tensor), and it determines the curvature tensor. So an `O(3)`-invariant set of curvature tensors in dimension 3 is the same as a set of triples of eigenvalues of `S_h`, without order. The Ricci tensor is `tr(S_h) h - S_h`. Constant curvature `κ` means `S_h = κh`. For a vector `w` we write `w^2` for the form `<w,·>^2`.

**Theorem.** *Let `N` be a closed orientable 3-manifold with a metric of constant curvature `κ`, let `a + b + c = 3κ` and `ε > 0`. Then `N` has a metric for which the eigenvalues of `S` are, at every point, within `ε` of `a, b, c`.*

The idea: ripples of high frequency in a direction `ξ` change `S` on the plane `ξ^⊥` as we like, as long as the change has mean 0 along `ξ`. So a pair of equal eigenvalues can be pulled apart, with a fixed sum. Doing this twice leads from `(κ,κ,κ)` to `(a,b,c)`.

## 1. One ripple

**Lemma 1.** *Let `φ` be a function on an open set `Q` in `N` with `dφ ≠ 0`, and `ξ = ∇φ/|∇φ|`. Let `P(x,t)`, for `x` in `Q` and `t` in `R`, be a smooth family of quadratic forms on `T_xN` that vanish on `ξ` (that is, `P(ξ,·) = 0`), of period 1 in `t`, with `∫_0^1 P(x,t) dt = 0`, and zero for `x` outside a compact subset of `Q`. Then for `Λ → ∞` there are metrics `h_Λ`, equal to `h` outside `Q`, with `h_Λ → h` in `C^1` and*

    S_(h_Λ)(x) = S_h(x) + P(x, Λφ(x)) + O(1/Λ)      uniformly in x.

*Proof.* Let `J` be the rotation by a quarter turn in the plane `ξ^⊥`. As `P` has mean 0, there is a smooth family `q(x,t)` of forms with `q(ξ,·) = 0`, of period 1 in `t`, with `∂_t^2 q(Jν,Jν) = -2|dφ|^(-2) P(ν,ν)` for `ν ⊥ ξ`. Put `h_Λ(x) = h(x) + Λ^(-2) q(x,Λφ(x))`. The first derivatives of `h_Λ - h` are `O(1/Λ)`, and the second derivatives are `∂_iφ ∂_jφ ∂_t^2q + O(1/Λ)`.
The curvature tensor is affine in the second derivatives of the metric, with coefficients that depend on the metric only, plus a function of the metric and its first derivatives. At the centre of normal coordinates the sectional curvature of the plane of two orthonormal vectors `e, e'` changes with the second derivatives of a perturbation `k` of the metric by `∂_e∂_(e')k(e,e') - ½∂_e∂_e k(e',e') - ½∂_(e')∂_(e')k(e,e)`; the full change is `-½ dφ^2 ∧ ∂_t^2q` (Kulkarni-Nomizu product) if the second derivatives are `dφ^2 ⊗ ∂_t^2q`. A component of this product is 0 unless `ξ` occurs in both pairs of indices. So `S(ξ,·)` does not change. For `ν ⊥ ξ` the plane `ν^⊥` is spanned by `ξ` and `Jν`, and `S(ν,ν)` changes by `-½|dφ|^2 ∂_t^2q(Jν,Jν) = P(ν,ν)`. All errors are `O(1/Λ)`. []

## 2. Pulling two eigenvalues apart

Let `v, u, u'` be vector fields on `N` that form an orthonormal frame for `h` at every point. For a complex number `z = ρe^(iθ)` let `T(z) = ρ( cos θ (u^2 - u'^2) + 2 sin θ u u' )`, where `2uu'` is the form `2<u,·><u',·>`. This is real linear in `z`. For numbers `λ, μ` and `r > 0` we consider the forms

    F(z) = λv^2 + μ(u^2 + u'^2) + rT(z).

Their eigenvalues are `λ, μ + r|z|, μ - r|z|`. If `z = e^(iθ)` with a real function `θ`, then `T(z) = w^2 - w'^2` for the orthonormal vector fields `w = cos(θ/2)u + sin(θ/2)u'` and `w' = -sin(θ/2)u + cos(θ/2)u'`.

**Lemma 2.** *There is a constant `C`, depending on `λ, μ, r` only, such that for `0 < η < 1`: if `|S_h - F(z_0)| <= η` with `z_0 = ρ_0e^(iθ_0)` for smooth functions `0 < ρ_0 <= 1` and `θ_0` on `N`, then there are a metric `h'` with `|h' - h| <= η` and a smooth real function `θ` with `|S_(h') - F(e^(iθ))| <= Cη`.*

*Proof.* *Loops.* The mean of `e^(iα cos 2πt)` over `0 <= t <= 1` is the Bessel function `J_0(α)`. It falls from 1 to 0 on `[0,j]`, where `j = 2.404...` is its first zero. So there is a smooth function `α` on `(0,1]` with values in `[0,j]`, equal to 0 near 1, with `|J_0(α(ρ)) - ρ| <= η` for all `ρ`. *Note that `j < π`.*

*Charts.* Near every point there is a function `φ` with `|∇φ/|∇φ| - v| <= η`. As `N` is compact of dimension 3, it is covered by finitely many open sets `Q_1,...,Q_m` with such functions `φ_1,...,φ_m`, so that no point lies in more than four of them. Let `χ_i : N -> [0,1]` be smooth with compact support in `Q_i`, such that the sets `{χ_i = 1}` cover `N`.

*Step `i`.* Suppose we have a metric `h_(i-1)` with `S = F(z_(i-1)) + error` and `z_(i-1) = ρe^(iθ)`, with smooth functions `0 < ρ <= 1` and `θ` on `N`. Let `α = α(ρ(x))` and

    P(x,t) = r χ_i(x) T( e^(iθ)( e^(iα cos 2πt) - J_0(α) ) ).

It has mean 0 in `t`. It is a form on the plane `v^⊥`; the smallest rotation that takes `v` to `ξ_i = ∇φ_i/|∇φ_i|` makes it a form on `ξ_i^⊥` and changes it by at most `Crη`. Lemma 1 with a large `Λ_i` gives `h_i`. Let `ψ = α cos(2πΛ_iφ_i(x))` and

    z_i = e^(iθ) ( (1-χ_i)ρ + χ_i e^(iψ) ).

Then `z_i - z_(i-1) = χ_i e^(iθ)(e^(iψ) - ρ)`, and this differs from the argument of `T` above by at most `|J_0(α) - ρ| <= η`. So `S_(h_i) = F(z_i) + error`, where the error has grown by at most `Cη` at the points of `Q_i`, and only by `O(1/Λ_i)` in all. *The bracket is never 0 and never a negative number:* `|ψ| <= j < π`, so `e^(iψ)` is not negative, and `(1-χ_i)ρ` is positive if `χ_i < 1`. So `z_i = ρ_ie^(iθ_i)` with smooth functions `0 < ρ_i <= 1` and `θ_i = θ + Arg(bracket)`, `-π < Arg < π`, on all of `N`.

*End.* Where `χ_i = 1`, we have `|z_i| = 1`. Where `|z_(i-1)| = 1`, we have `α = 0`, so `P = 0` and `z_i = z_(i-1)`. So after `m` steps `|z_m| = 1` everywhere. Every point was in at most four of the `Q_i`, and we choose `Λ_1, Λ_2, ...` one after the other, so large that all terms `O(1/Λ_i)` together, and the change of the metric and of the frame, are at most `η`. []

## 3. Proof of the Theorem

Small changes of `a, b, c` with a fixed sum are allowed. So let `a > b > c` and `a - b ≠ b - c`. A closed orientable 3-manifold is parallelizable (Stiefel). So let `e_1, e_2, e_3` be an orthonormal frame on `N`, let `h` have curvature `κ`, and let `η > 0` be small.

*Case `b - c > a - b`.* Then `a - κ = ( (a-b) + (a-c) )/3 = ( 2(a-b) + (b-c) )/3 < b - c`.

*First splitting.* Take `v = e_3`, `u = e_1`, `u' = e_2`, `λ = μ = κ`, `r = a - κ`, and `z_0 = η`. Then `|S_h - F(z_0)| = O(η)`. Lemma 2 gives a metric `h'` and orthonormal vector fields `w, w'`, orthogonal to `e_3`, with

    S_(h') = a w^2 + κ e_3^2 + (2κ - a) w'^2 + O(η).

*Second splitting.* Take `v = w`, `u = e_3`, `u' = w'` (orthonormalized for `h'`; the change is `O(η)`), `λ = a`, `μ = (b+c)/2`, `r = (b-c)/2`. As `κ + (2κ - a) = b + c`, the form above is `F(z_0) + O(η)` with the constant `z_0 = (a-κ)/(b-c)`, which lies between 0 and 1. Lemma 2 gives a metric with

    S = a w^2 + ((b+c)/2 + (b-c)/2) w_1^2 + ((b+c)/2 - (b-c)/2) w_2^2 + O(η) = a w^2 + b w_1^2 + c w_2^2 + O(η)

in an orthonormal frame `w, w_1, w_2`. The constants in `O(η)` depend on `a, b, c` only.

*Case `b - c < a - b`.* Apply the first case to `-c > -b > -a` with all signs changed: nothing above used the sign of `S`. In detail: the first splitting with `r = κ - c` gives the eigenvalues `2κ - c, κ, c`; the second one, in the plane of the first two, takes them to `a, b`, because `κ - c = ( (a-b) + 2(b-c) )/3 < a - b`. []

## 4. Consequences

**Corollary 1.** *Let `U` be a nonempty open `O(3)`-invariant set of curvature tensors in dimension 3. Then all closed orientable hyperbolic 3-manifolds have metrics with curvature in `U`, or all closed orientable spherical ones have.*

*Proof.* `U` contains a tensor with eigenvalues `a, b, c` and `a + b + c ≠ 0`. Scale the metric of constant curvature on `N` so that `3κ = a + b + c`, and apply the Theorem. []

**Corollary 2.** *Let `M` be a closed 3-manifold, `g` a metric on `M`, and `U` an open `O(3)`-invariant set that contains the curvature of `g`. Then infinitely many closed 3-manifolds have metrics with curvature in `U`, and they can be chosen so that either no two of them have a common finite cover, or their fundamental groups are finite and of pairwise different orders. In both cases infinitely many of them are not finite covers of `M`.*

*Proof.* There are infinitely many closed orientable hyperbolic 3-manifolds no two of which have a common finite cover (for example arithmetic ones with different invariant trace fields), and at most one of them covers `M`, because two finite covers of `M` have a common finite cover. In the spherical case take lens spaces with fundamental groups of pairwise different orders: a finite cover of `M` with a finite fundamental group has a fundamental group of order at most that of `M`. []

**Corollary 3.** *Let `A(g)` be the set of all curvature tensors of `g`. If `A(g)` has an interior point, then Corollary 2 holds with `A(g)` in place of `U`. The set of metrics with this property contains an open and dense set.*

*Proof.* The first statement is Corollary 2 for the interior of `A(g)`; only `U ≠ ∅` was used. If at one point the three eigenvalues of `S_g` are distinct and have linearly independent differentials, then `A(g)` has an interior point by the inverse function theorem. This condition on `g` is open. It is dense: a small change of the metric near one point changes `S` and its first derivatives there by any small amount that satisfies the Bianchi identity `Σ_j ∇_jS_(ij) = 0`, and in this identity the derivatives of the diagonal entries can be chosen freely, with suitable derivatives of the other entries. []

In Corollary 3 the manifolds `N` have metrics `h` with `A(h)` contained in `A(g)`. Whether the two sets can be equal is a different question, which we do not treat.

**The two sides cannot be improved to one.** For `U` near `(1,1,1)` all manifolds with curvature in `U` are spherical (Hamilton), and for `U` near `(-1,-1,-1)` they are hyperbolic (Perelman). So both cases of Corollary 1 are needed.
