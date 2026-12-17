---
rg: 2
id: positive-definite-repulsion-excess-is-convex-proof
kind: route
title: "Apply the generator of births and deaths twice: positivity of g turns the result into a bound for the variance, and the inverse of that bound is the second derivative of the mean-field energy"
target: positive-definite-repulsion-excess-is-convex
requires: []
---

**The idea.** Let particles be born and die so that the Gibbs state is in equilibrium. The square of the generator contains the repulsion as a positive quadratic form. By duality this bounds every variance from above. The variance is the second derivative of the pressure, so its inverse, the second derivative of the free energy, is bounded from below by that of the mean-field energy.

Notation: `V` is the volume, `λ = e^h ≤ ℓ`, `X` a configuration, `D_xF(X) = F(X+x) - F(X)`, `π_X(x) = λ(x) exp(-Σ_{y∈X} φ(x-y))`, and `⟨·,·⟩` the scalar product of `L²(V)`.

## 1. The identity

Let `LF(X) = Σ_{x∈X} (F(X-x) - F(X)) + ∫ π_X(x) D_xF(X) dx`. The Gibbs state is reversible for `L`, and `-E[F LG] = E ∫ π_X(x) D_xF D_xG dx`. Let `𝒟` be the set of bounded `F` that vanish when `X` has more than some number of particles. For `F ∈ 𝒟` a direct computation gives

    -D_x(LF) = D_xF + ∫ π_X(y) g(x-y) D_yF dy - L_x(D_xF),

where `L_x` is the same generator for the activity `λ(y) e^{-φ(x-y)}`. For fixed `x` the measure `π_X(x) dP(X)` is reversible for `L_x`, so the last term contributes something nonnegative to `E[(LF)²] = -E ∫ π_X(x) D_xF D_x(LF) dx`. Hence

    E[(LF)²] ≥ E Q_X(DF),    Q_X(f) = ∫ π_X f² + ∫∫ π_X(x) f(x) g(x-y) π_X(y) f(y).        (1)

## 2. The equation `-LΨ = F - E F`

*`𝒟` is a core of `L`.* Let `G ∈ L²` with `E[G(F - LF)] = 0` for all `F ∈ 𝒟`. By reversibility `G - LG = 0` almost everywhere. Multiply by `χ²G`, where `χ` depends only on the number `n` of particles, is 1 for `n ≤ N`, 0 for `n ≥ 2N` and linear between. From

    D_x(χ²G) D_xG = (D_x(χG))² - (D_xχ)² G(X) G(X+x)

we get `E χ²G² ≤ E ∫ π_X (D_xχ)² |G(X) G(X+x)| dx ≤ N^{-2} (ℓ|V| + 2N) E G²`, which tends to 0. So `G = 0`.

*Gap.* By (1) and positivity of `g`, `E[(LF)²] ≥ E[F(-LF)]` on `𝒟`, hence on the domain of `L`. So the spectrum of `-L` lies in `{0} ∪ [1,∞)`. If `LF = 0`, then `D_xF = 0` almost everywhere and `F` is constant. Therefore `-LΨ = F - E F` has a solution in the domain of `L` for every `F ∈ L²`. Since `0 ≤ E Q_X(f) ≤ (1 + ℓ∫g) E ∫ π_X f²`, inequality (1) passes to `Ψ` by approximation from `𝒟`.

## 3. Proof of (a)

Let `F = Σ_x u(x)`, or any `F` in the form domain of `L`. (`Σ_x u(x)` is not in `𝒟`, but `χF → F` in the form norm for the `χ` of step 2, by the same estimate.) Put `v = π_X DΨ`. Then `Q_X(DΨ) = ⟨v, (π_X^{-1} + g) v⟩`, and by Cauchy-Schwarz

    Var F = E ⟨DF, v⟩ ≤ ( E ⟨DF, (π_X^{-1}+g)^{-1} DF⟩ )^{1/2} ( E Q_X(DΨ) )^{1/2},    E Q_X(DΨ) ≤ E[(LΨ)²] = Var F.

So `Var F ≤ E ⟨DF, (π_X^{-1}+g)^{-1} DF⟩`. On finitely many sites this is Theorem 3.12 of Z. Chen and S. Wang (arXiv:2609.23994), with the same proof. For `F = Σ_x u(x)` we have `D_xF = u(x)`. For every `w`

    ⟨u, (π_X^{-1}+g)^{-1} u⟩ ≤ ∫ π_X (u - g*w)² + ⟨w, g*w⟩,

because the left side is the minimum of the right side over `w`. The right side is linear in `π_X`, and `E π_X(x) = ρ(x)`. Taking the mean gives (a).

## 4. Proof of (b)

Let `ρ_0`, `ρ_1` be densities with bounded logarithm and `ρ_t = (1-t)ρ_0 + tρ_1`. *Each `ρ_t` belongs to a bounded field `h_t`, smooth in `t`:*

* A priori: `ρ = e^h E exp(-Σφ)` and Jensen's inequality give `log ρ ≤ h ≤ log ρ + φ*ρ`.
* Open: the derivative of `h ↦ ρ` is the covariance operator `C`, multiplication by `ρ` plus a bounded kernel. It is injective on `L²`, since `Var(Σu) = 0` forces `u = 0`; so it is invertible on `L²`, and on `L^∞`, because the kernel maps `L²` to `L^∞`. The implicit function theorem applies.
* Closed: for `t_n → t` the activities `e^{h_n}` are bounded, so a subsequence converges weakly*. Then the means of `exp(-Σ_y φ(x-y))` converge uniformly in `x`, and so do the activities, by the formula for `ρ`.

`F` is the Legendre transform of `P`, so along the segment `F' = ⟨h_t, ρ'⟩` and `F'' = ⟨ρ', C^{-1} ρ'⟩`. By (a), `C ≤ (ρ^{-1}+g)^{-1}`, so `F'' ≥ ⟨ρ', (ρ^{-1}+g) ρ'⟩ = F_0''`. So `E` is convex on such segments. Densities that come close to 0 are first mixed with a little of a constant density; `F` is convex and lower semicontinuous, so nothing is lost when the share of the constant tends to 0.

## 5. Proof of (c) and (d)

`F[ρ]` is the least value of energy minus entropy among all states with density `ρ`. The Poisson process with density `ρ` gives `F[ρ] ≤ ∫(ρ log ρ - ρ) + (1/2)∫∫ρφρ`, which is the upper bound in (c). It also has the largest entropy, and `φ ≥ 0`, so `F[ρ] ≥ ∫(ρ log ρ - ρ)`, that is `E[ρ] ≥ -(1/2)∫∫ρgρ`. Now replace `ρ` by `tρ`: `e(t) = E[tρ]` is convex, `e(0) = 0`, and `|e(t)| ≤ C t²`. So `e` has slope 0 at `t = 0`, and `E[ρ] = e(1) ≥ 0`.

(d) `E` is convex and invariant under translations. So `E[ρ_0]` is at most the mean of `E` over the translates of `ρ`, which is `E[ρ]`.

*The example.* `φ - g = -log(1-g) - g ≤ g²/(2(1-g)) ≤ ε g/(2(1-ε))`, and `∫∫ρgρ ≤ ∫g ∫ρ²`. ∎
