---
rg: 2
id: particles-that-like-mirror-images-form-a-crystal-proof
kind: route
title: "At infinite distance the reward for mirror images is a sum over three waves whose six prescribed lengths fix the lattice; a tangent to the pressure keeps it at every distance at once"
target: particles-that-like-mirror-images-form-a-crystal
requires: [particles-that-like-triangles-form-a-crystal]
---

Notation as in the claim. Sections 4 and 5 follow sections 4 and 5 of `particles-that-like-triangles-form-a-crystal-proof`, which we call [T].

## 1. The interaction

**Rings.** The dual lattice of `L` is `L* = { K : K·x ∈ 2πℤ for all x ∈ L }`. Let `a_0, b_0, c_0` be a basis of it, and

    k_1, ..., k_6 = |a_0|, |b_0|, |c_0|, |b_0-2a_0|, |c_0-2b_0|, |a_0-2c_0|.

All `k_i` are positive. Let the Fourier transform `ĝ_i` be `≥ 0`, positive for `|K| = k_i`, and zero unless `| |K| - k_i | < η`, with `0 < η < min k_i`.

*If `η` is small enough and the six lengths `|a|, |b|, |c|, |b-2a|, |c-2b|, |a-2c|` differ from `k_1, ..., k_6` by less than `η`, then `a, b, c` are linearly independent and form a basis of the dual lattice of some `SL`, where the distance of `S` from some rotation is less than `δ`.* The reason: `4a·b = |b|² + 4|a|² - |b-2a|²`, and in the same way for `b·c` and `c·a`. So the matrix of scalar products of `a, b, c` depends continuously on the six lengths. For small `η` it is as close as we like to that of `a_0, b_0, c_0`, and still positive definite. Vectors with nearly the same scalar products are nearly the same up to an isometry. So `(a,b,c)` is close to `(Oa_0, Ob_0, Oc_0)` with `O` orthogonal, and the lattices with these dual bases are `SL` and `OL`, with `S` close to `O`. If `O` is not a rotation, take `-S` and `-O`, since `-L = L`. We fix such an `η`.

**Bounds.** By the hard core there is a `G` with `Σ_{y∈X} |g_i(x-y)| ≤ G` for all `i`, `x` and `X`. So `|u_i| ≤ G`. On a torus `Λ` the integral over `p` runs over `Λ`, those over `q-p` and `r-p` over `ℝ³`. Then `|T_l| ≤ C|Λ|` with `C = G⁶`.

Each of the six places `ψ_1, ..., ψ_6 = 2p-r, 2q-p, 2r-q, p, q, r` is `p` plus a combination of `q-p` and `r-p`. So for fixed `q-p` and `r-p` one can integrate over `p` first, and for all `i` and `y`

**(1)** `∫ dp ∫∫ χ_l(q-p) χ_l(r-p) |g_i(ψ_i-y)| dq dr = ∫|g_i|`.

* *Particles.* Multiplied out, `T_l` is a sum over six particles, one for each place, coincidences allowed. If they are different, then the integral of the absolute value of the term over five of them is at most `Π_i ∫|g_i|`, by (1). If some coincide, keep one factor for each different particle and bound the others by `sup|g_i|`. So all terms, with one to six particles, are absolutely integrable, with bounds that do not depend on `l`.
* *Symmetry.* The `g_i` and `χ_l` are radial, and an isometry of `ℝ³` commutes with combinations whose coefficients have sum 1. So each term is invariant under all isometries.
* *Energy of one particle.* With all others it is at most `C' = G⁵ Σ_i ∫|g_i|` in `T_l`, for every `l`, by (1). So for `w ∈ ℓ^1` the energy `-Σ w_l T_l` is at least `-C' Σ|w_l|` per particle. For each `l` the function `χ_l` has bounded support, and the `g_i` decay fast. So the part of the energy that comes from terms reaching farther than `D` goes to 0 for `D → ∞`, uniformly in `X`.

## 2. A model crystal

Let `ν` have one particle in each ball of volume `β` round the points of `L`, uniform and independent, everything shifted by one uniform vector. The balls are so small that the hard core holds and that the mean `b(K)` of `e^{iK·x}` over a ball round 0 is positive for `|K| ≤ max k_i + η`. Let `n_0` be the density of `L`, and take tori `Λ_m` with periods in `mL`. Let `P_m(w)` be the logarithm of the partition function per volume. Jensen's inequality gives

**(2)** `P_m(w) ≥ s + Σ_l w_l T_l(ν on Λ_m)`, with `s = n_0 log β`.

## 3. The reward at infinite distance

For a translation-invariant state `μ` let `T_l(μ)` be the mean per volume. In an ergodic state let `M^i_K` be the limit of the means of `u_i(x)e^{-iK·x}` over large balls, along a fixed sequence of radii. It is the component of `u_i` in the eigenspace of the translations for `K`, and `|M^i_K|` is constant.

**Lemma.** For every translation-invariant `μ`

    T_l(μ) → Φ(μ) := E_μ Σ_{a,b,c} M^1_a M^2_b M^3_c M^4_{b-2a} M^5_{c-2b} M^6_{a-2c}      for l → ∞.

*Proof.* `T_l(μ)` is the mean of its values in the ergodic components and bounded by `C`. So let `μ` be ergodic. Let `v_i` be the projection of `u_i` to the closed span of all eigenvectors. It is a conditional expectation, so `|v_i| ≤ G`. The spectral measure of `u_i - v_i` has no atoms. Replace the six factors one after the other by `v_i`. In each step the difference is a mean in which one factor is a bounded function `f` without atoms and the five others are bounded.

*(i) A factor `f` without atoms makes the limit 0.* Let `ψ` be the place at which `f` stands. The five other places split into two groups `A` and `B`, neither of which has `ψ` in its span:

* `ψ = p`: `A = {q, r, 2r-q}`, `B = {2p-r, 2q-p}`;
* `ψ = 2p-r`: `A = {p, q, 2q-p}`, `B = {r, 2r-q}`;
* the four others by turning `p → q → r → p`.

So there are `α, β ∈ ℝ³`, values for `(p,q,r)`, with `ψ(α) = ψ(β) = 1`, all of `A` zero on `α` and all of `B` zero on `β`. For `ψ = p` take `α = (1,0,0)`, `β = (1,1/2,2)`; for `ψ = 2p-r` take `α = (0,0,-1)`, `β = (1/2,0,0)`; the others again by turning.

Shift `(p,q,r)` by `αs + βt`, where `s` runs over the ball `B_H` and `t` over the ball `B_{H'}`. The state is invariant and `χ_l` changes little, so the mean changes by at most `O((H+H')/l)`. Now `f` stands at `ψ+s+t`. The product of the factors in `A` depends on `t` but not on `s`, that of the factors in `B` on `s` but not on `t`. Take out first the one and then the other by the Cauchy-Schwarz inequality. For each configuration and all `p, q, r`

    | mean_{s,t} |⁴ ≤ C_1 mean_{s,s'∈B_H} | mean_{t∈B_{H'}} f(ψ+s+t) f(ψ+s'+t) |².

Take the expectation. By invariance `ψ+s` drops out, and with `D_x = f(0)f(x)`

    |mean|⁴ ≤ C_2 mean_{s,s'∈B_H} E | mean_{t∈B_{H'}} (D_{s'-s} shifted by t) |² + O((H+H')/l).

First let `l → ∞`, then `H' → ∞`. By the mean ergodic theorem the right side tends to `C_2 mean_{s,s'} c_f(s'-s)²` with `c_f(x) = E f(0)f(x)`. Then let `H → ∞`. By Wiener's theorem this goes to 0, since `f` has no atoms.

*(ii) Eigenvectors.* Each `v_i` is a limit in `L²` of finite sums `Σ c_K M^i_K` with `0 ≤ c_K ≤ 1`, bounded by `G`: Fejér sums, as in [T]. The error in `T_l` is at most a constant times the distance in `L²`, for all `l`. For finite sums let the waves at `2p-r, 2q-p, 2r-q, p, q, r` be `a, b, c, K_4, K_5, K_6`. The mean over `q-p` and `r-p` goes to 1 if

    2b - c + K_5 = 0   and   -a + 2c + K_6 = 0,

and to 0 otherwise. Only `a + b + c + K_4 + K_5 + K_6 = 0` occurs, by invariance. Together this means `K_4 = b-2a`, `K_5 = c-2b`, `K_6 = a-2c`. The product of the six waves does not change under shifts, so it is constant. The map `(a,b,c) → (b-2a, c-2b, a-2c)` is one to one, since its determinant is `-7` in each coordinate. So by the Cauchy-Schwarz inequality the sum converges absolutely, and it is at most `Π_i (Σ_K |M^i_K|²)^{1/2} ≤ G⁶`. ∎

`M^i_K = 0` unless `| |K| - k_i | < η`. So only `a, b, c` as in section 1 count. For `ν` the waves are the vectors of `L*`, finitely many lie in the rings, and for a lattice with a point at 0 the strength is `ĝ_i(K) n_0 b(K) ≥ 0`. The product of six waves with sum 0 does not change under shifts. So all terms of `Φ(ν)` are `≥ 0`, and the one for `a_0, b_0, c_0` is positive:

    Φ(ν) ≥ Π_i ( ĝ_i(k_i) n_0 b(k_i) ) > 0.

(`ĝ_i` and `b` depend only on the length.)

## 4. Order at all distances at once

Section 4 of [T] uses the following and nothing else: `|T_l| ≤ C|Λ|`; the energy of one particle is at most `C'`, for all `l`, also on the torus, where (1) holds in the same way; the uniformly small far parts; the inequality (2); that each `T_l` is continuous on states; and the lemma for the two states `μ` and `ν`. All this holds here. So for each `ε > 0` there are weights `w_l ≥ 0` with `Σ w_l ≤ (1-s)/ε` and a translation-invariant Gibbs state `μ` with `T_l(μ) ≥ T_l(ν) - ε` for all `l`. By the lemma

    Φ(μ) ≥ Φ(ν) - ε,

which is positive for `ε < Φ(ν)`.

*Source.* This is Proposition 1 of A. van Enter and J. Miękisz (Comm. Math. Phys. 134, 1990, 647-651), quoted there from R. B. Israel's book for spins on a lattice, with the cone of all `-Σ w_l T_l`, `w_l ≥ 0`, carried over to particles with a hard core.

*Size of the reward.* So the sum of the weights can be kept below any number above `(1-s)/Φ(ν)`. This number depends on the lattice, the functions `g_i` and the size of the balls in `ν`, and it can be large. Nothing here says that a weak reward is enough.

## 5. The crystal

The ergodic components of `μ` are Gibbs states. With positive probability a component `ω` has `Φ(ω) ≠ 0`. So there are `a, b, c` for which all six factors `M^1_a, M^2_b, M^3_c, M^4_{b-2a}, M^5_{c-2b}, M^6_{a-2c}` are not 0. Then all six vectors lie in their rings, and section 1 applies: `a, b, c` are linearly independent. A shift by `v` moves the phases of `M^1_a, M^2_b, M^3_c` by `a·v, b·v, c·v`, up to a common sign. So the three phases are together uniform. Let `B` be the event that all three lie in `[0, π/2)`. It has probability `1/64`. The `M^i_K` do not notice a change of `X` in a bounded set, so `P = ω( · | B)` is a Gibbs state.

* *The density.* Its Fourier coefficient at `a` is `E_P M^1_a/ĝ_1(a)`, where `ĝ_1(a) ≠ 0` because `M^1_a ≠ 0`. It is not 0, since `|M^1_a|` is constant and all phases lie in one quarter circle. The same holds for `b` and `c`.
* *The translations.* If `a·v`, `b·v` and `c·v` lie in `2πℤ`, the shift by `v` keeps `ω` and `B`, so it keeps `P`. Otherwise it turns one of the three quarter circles into another one, so it changes `P`, and by the Fourier coefficients also the density. So these `v` form the lattice whose dual lattice has the basis `a, b, c`. By section 1 it is `SL` with `S` as in the Theorem. ∎

*Pure phases.* In almost every extremal component of `ω` the quantities `M^1_a`, `M^2_b` and `M^3_c` are constant, because they do not notice changes in bounded sets, and they are not 0. A shift that keeps such a component must keep all three. So it belongs to `SL`.

## 6. Example: nearly cubic

Let `L = (2π/k)ℤ³` with `0 < k < 2π`, and `a_0, b_0, c_0` perpendicular of length `k`. The other three lengths are `√5 k`, so two functions are enough, one for the images and one for `p, q, r`. Let the rings be `| |K|/k - 1 | < η` and `| |K|/(√5k) - 1 | < η`. Then `|a·b|, |b·c|, |c·a| ≤ 5ηk²`, while `|a|², |b|², |c|² ≥ (1-η)²k²`. If `10η < (1-η)²`, the matrix of scalar products is dominated by its diagonal, so it is invertible. Hence `η = 1/12` is small enough to give a lattice of rank three. For `ν` exactly the `6·4·2 = 48` triples of perpendicular shortest dual vectors count.
