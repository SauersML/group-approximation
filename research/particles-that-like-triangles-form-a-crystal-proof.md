---
rg: 2
id: particles-that-like-triangles-form-a-crystal-proof
kind: route
title: "At infinite distance the reward for triangles is a sum of products of three waves at 120 degrees; a tangent to the pressure keeps it at every distance at once"
target: particles-that-like-triangles-form-a-crystal
requires: []
---

Notation as in the claim. `R` is also multiplication by `e^{iπ/3}`, so `R^3 = -1` and `R - 1 = R^2`.

## 1. The interaction

By the hard core `Σ_{p∈X} |g(y-p)| ≤ G` for all `y` and `X`, so `|u| ≤ G`. On a torus `Λ` the integral over `x` runs over `Λ` and the one over `r` over the plane. Then `|T_l| ≤ C|Λ|` with `C = G^3`.

* *Particles.* Multiplied out, `T_l` is a sum over triples of particles of

      F_l(p_1,p_2,p_3) = ∫∫ χ_l(r) g(x-p_1) g(x+r-p_2) g(x+Rr-p_3) dr dx,

  coincidences allowed. For different particles `∫∫ |F_l| dp_2 dp_3 ≤ (∫|g|)^3`. For each coinciding particle one factor `∫|g|` becomes `sup|g|`, since `∫χ_l = 1`.
* *Symmetry.* `g` and `χ_l` are radial and `R` commutes with rotations. A reflection turns `R` into `R^{-1}`, and the substitution `r → Rr` turns it back.
* *Energy of one particle.* With all others it is at most `C' = 3G² ∫|g|` in `T_l`, for every `l`. So for `w ∈ ℓ^1` the energy `-Σ w_l T_l` is at least `-C' Σ|w_l|` per particle. The part that comes from triples reaching farther than `D` goes to 0 for `D → ∞`, uniformly in `X`.

*Gibbs states* are those that satisfy the DLR equations.

## 2. A model crystal

Let `Γ` be the triangular lattice whose six shortest dual vectors have length `k`. Its spacing is `4π/(√3 k) > 1`. Let `ν` have one particle in each disk of area `β` round the points of `Γ`, uniform and independent, everything shifted by one uniform vector. The disks are so small that the hard core holds and that the mean `b` of `e^{iK·x}` over a disk is positive for `|K| = k`. Let `n_0` be the density of `Γ`, and take tori `Λ_m` with periods in `mΓ`. Let `P_m(w)` be the logarithm of the partition function per area. Jensen's inequality gives

**(1)** `P_m(w) ≥ s + Σ_l w_l T_l(ν on Λ_m)`, with `s = n_0 log β`.

## 3. The reward at infinite distance

For a translation-invariant state `μ` let `T_l(μ) = E_μ ∫ χ_l(r) u(0)u(r)u(Rr) dr`, the mean per area. In an ergodic state let `M_K` be the limit of the means of `u(x)e^{-iK·x}` over large disks, along a fixed sequence of radii. It is the component of `u` in the eigenspace of the translations for `K`, and `|M_K|` is constant.

**Lemma.** For every translation-invariant `μ`

    T_l(μ) → Φ(μ) := E_μ Σ_K M_K M_{R²K} M_{R⁴K}      for l → ∞.

*Proof.* `T_l(μ)` is the mean of its values in the ergodic components and bounded by `C`. So let `μ` be ergodic. Let `v` be the projection of `u` to the closed span of all eigenvectors. It is a conditional expectation, so `|v| ≤ G`. The spectral measure of `f = u - v` has no atoms.

*(i) `f` does not count.* Let `h` be bounded and `V_r = f(r)h(Rr)`. For fixed `H`, a mean over shifts `s` in the disk `B_H` and the Cauchy-Schwarz inequality give

    ‖ mean_{r∈B_l} V_r ‖² ≤ mean_{s,s'∈B_H} mean_{r∈B_l} ⟨V_{r+s}, V_{r+s'}⟩ + O(H/l).

By invariance `⟨V_{r+s}, V_{r+s'}⟩ = E[ f(s)f(s') h(Rs+(R-1)r) h(Rs'+(R-1)r) ]`. As `R - 1 = R²` is a rotation, the mean ergodic theorem applies to the mean over `r`, and the limit is `c_f(s-s') c_h(R(s-s'))`, with `c_f(s) = E f(0)f(s)` and `c_h` in the same way. So the limsup is at most a constant times `mean_{s,s'} |c_f(s-s')|`. By Wiener's theorem this goes to 0 for `H → ∞`. If `f` and `h` change places, `1 - R = -R²` appears, again a rotation. So `u(r)u(Rr)` may be replaced by `v(r)v(Rr)`, and then `u(0)` by `v(0)`, because the limit is measurable with respect to the eigenvectors.

*(ii) Eigenvectors.* `v` is a limit in `L²` of finite sums `p = Σ c_K M_K` with `0 ≤ c_K ≤ 1` and `|p| ≤ G`: Fejér sums on the compact group that belongs to finitely many eigenvectors. The error in `T_l` is at most `3G² ‖v-p‖` for all `l`. For `p` the mean over `r` of `e^{i(K_1 + R^{-1}K_2)·r}` goes to 1 if `K_1 = -R^{-1}K_2 = R²K_2`, and to 0 otherwise. Only `K_0 + K_1 + K_2 = 0` occurs. Together this means `(K_1, K_0, K_2) = (K, R²K, R⁴K)`. The product `M_K M_{R²K} M_{R⁴K}` does not change under shifts, so it is constant. The sum converges absolutely, since `Σ |M_K|² ≤ G²`. ∎

`M_K = 0` unless `k/2 < |K| < 3k/2`; in particular `M_0 = 0`. For `ν` only the six shortest dual vectors of `Γ` count, because the next ones have length `√3 k`. The product is the same for all six, and it is positive, as one sees for a lattice with a point at 0. So

    Φ(ν) = 6 ( ĝ(k) n_0 b )³ > 0.

## 4. Order at all distances at once

`|P_m(w) - P_m(w')| ≤ C|w-w'|_1` and `0 ≤ P_m(0) ≤ 1`. So along a subsequence `P_m(w) → P(w)` for all `w ∈ ℓ^1`, and `P` is convex. Let `a_l = T_l(ν)`. For each `l` the value of `T_l` for `ν` on `Λ_m` goes to `a_l`, and its absolute value is at most `C`. So by (1) `P(w) - Σ w_l a_l ≥ s` for all `w`. Let `ε > 0`. Ekeland's principle on the closed cone of all `w ≥ 0`, started at `w = 0`, gives a `w ≥ 0` with `Σ w_l ≤ (1-s)/ε` and

**(2)** `P(w') - P(w) ≥ Σ (w'_l - w_l) a_l - ε|w'-w|_1` for all `w' ≥ 0` in `ℓ^1`.

Let `𝒢` be the set of translation-invariant Gibbs states for this `w`. It is convex and compact.

*Step 1. For each `v ≥ 0` in `ℓ^1` there is `μ ∈ 𝒢` with `Σ v_l T_l(μ) ≥ Σ v_l (a_l - ε)`.* For `δ > 0` let `μ_{m,δ}` be the Gibbs state on `Λ_m` for the weights `w + δv ≥ 0`. By convexity

    Σ v_l T_l(μ_{m,δ}) ≥ ( P_m(w+δv) - P_m(w) )/δ.

First let `m → ∞` along the subsequence, then `δ → 0`, and use (2). It remains to see that the limits are Gibbs states.

* *`m → ∞`.* On `Λ_m` all `l > √m` together change the energy of a particle by at most `C' Σ_{l>√m} (w_l + δv_l)`, which goes to 0. For `l ≤ √m` the torus and the plane give the same, up to the tails of `g`. So the conditional probabilities in a bounded set converge uniformly. They are continuous in the outside, except on a set of probability 0.
* *`δ → 0`.* The energies differ by at most `δC'|v|_1` per particle, so the conditional probabilities converge uniformly.

Each `T_l` is continuous on states, and `Σ_{l>N} v_l T_l` is small uniformly, so the inequality passes to the limits.

*Step 2. One `μ` for all `v`.* The set `S = { (T_l(μ))_l : μ ∈ 𝒢 }` is convex and weak-* compact in `ℓ^∞`. The set `Q = { t : t_l ≥ a_l - ε for all l }` is convex and weak-* closed. If they did not meet, there would be `v ∈ ℓ^1` with `sup_S Σ v_l t_l < inf_Q Σ v_l t_l`. The right side is finite only if `v ≥ 0`, and then it is `Σ v_l (a_l - ε)`. This contradicts step 1.

So there is `μ ∈ 𝒢` with `T_l(μ) ≥ T_l(ν) - ε` for all `l`. By the lemma, used for the two states `μ` and `ν` only,

    Φ(μ) ≥ Φ(ν) - ε,

which is positive for small `ε`.

## 5. The crystal

The ergodic components of `μ` are Gibbs states. With positive probability a component `ω` has `Φ(ω) ≠ 0`. So there is a `K ≠ 0` for which `M_K`, `M_{R²K}` and `M_{R⁴K}` are all not 0. `K` and `R²K` are linearly independent. A shift by `v` multiplies `M_K` by `e^{iK·v}` or its inverse, depending on the convention, so the phases of `M_K` and `M_{R²K}` are together uniform on the torus of pairs. Let `B` be the event that both lie in `[0, π/2)`. It has probability 1/16. The `M_K` do not notice a change of `X` in a bounded set, so `P = ω( · | B)` is a Gibbs state.

* *The density.* Its Fourier coefficient at `K` is `E_P M_K/ĝ(K)`, where `ĝ(K) ≠ 0` because `M_K ≠ 0`. It is not 0, since `|M_K|` is constant and all phases lie in one quarter circle. The same holds for `R²K`.
* *The translations.* If `K·v` and `R²K·v` lie in `2πℤ`, the shift by `v` keeps `ω` and `B`, so it keeps `P`. Otherwise it turns one of the two quarter circles into another one, so it changes `P`, and by the Fourier coefficients also the density. The vectors `K` and `R²K` have the same length and an angle of 120 degrees. So these `v` form a triangular lattice. ∎

*Pure phases.* In almost every extremal component of `ω` the quantities `M_K` and `M_{R²K}` are constant, because they do not notice changes in bounded sets, and they are not 0. A shift that keeps such a component must keep both. So it belongs to the same triangular lattice.
