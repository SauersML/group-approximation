---
rg: 2
id: slowly-decaying-radial-pair-potential-has-a-crystal-proof
kind: route
title: "Pairs can reward one wave length at every distance; three waves of one length add up to zero only at 120 degrees, so the small triangles of a dense packing force the large ones"
target: slowly-decaying-radial-pair-potential-has-a-crystal
requires: [particles-that-like-triangles-form-a-crystal]
---

Notation as in the claim. We write [T] for `particles-that-like-triangles-form-a-crystal-proof` and use its sections 3, 4 and 5. `R` is the turn by 60 degrees, so `R³ = -1`. `C` is a constant that depends only on `g` and `a`; in particular it does not depend on `s`, `l` or the state. We take `s` so close to 1 that `ĝ = 1` near `|q| = k` too.

## 1. Setting

`D = 2/√3` is the largest density of points with distances at least 1. The ring outside which `ĝ = 0` is so thin that it contains no dual vectors of the closest packing except the six shortest, and that three vectors of the ring with sum 0 always have angles within 5 degrees of 120. For a configuration `X` let `u(x) = Σ_{p∈X} g(x-p)`. By the hard core `|u| ≤ C_0`. Put

    T_l(X) = ∫ dx ∫ f_l(r) u(x) u(x+r) dr = Σ_{p,p'∈X} F_l(p-p').

*The model crystal `ν`.* Let `Γ` be the triangular lattice with spacing `s`; its shortest dual vectors have length `k`. `ν` has one particle in the disk of radius `(s-1)/2` round each point of `Γ`, uniform and independent, everything shifted by one uniform vector. The hard core holds. Let `n_0` be its density and `b` the mean of `e^{iK·x}` over such a disk for `|K| = k`. For `s → 1` we have `n_0 → D` and `b → 1`.

## 2. The potential

`J_0(k|x|)` is the mean of `e^{iK·x}` over the circle `|K| = k`. So `f̂_l(q)` is `c_l` times the mean of `l â(l(q-K))` over this circle. Hence `f̂_l ≥ 0`, the numbers `c_l` lie between two positive constants, and

**(1)** `0 ≤ f̂_l ≤ C` for all `l`,  `f̂_l = 1` for `|q| = k`,  `f̂_l(q) → 0` for all other `q`.

* *Size.* `|f_l(x)| ≤ C l^{-1} (1+|x|)^{-1/2}`, with support in `|x| ≤ l`, and `g * g` is a Schwartz function. So `|F_l(r)| ≤ C l^{-1}(1+r)^{-1/2}` for `r ≤ 2l`, and `|F_l(r)| ≤ C_N r^{-N}` for `r > 2l`. Hence

      |φ(r)| ≤ C r^{-3/2} Σ_{l ≥ r/2} w_l + C_N r^{-N} Σ_l w_l = o(r^{-3/2}).

  Moreover `∫ |F_l|^{4/3} ≤ C l^{-4/3} ∫_0^{2l} r^{-2/3} r dr + C ≤ C`, and `F_l` is bounded. So `φ` lies in `L^p` for every `p ≥ 4/3`.
* *Integrability.* The Fourier transform of `F_l - f_l` is `(ĝ² - 1) f̂_l`. It vanishes near the circle `|q| = k`, and elsewhere `f̂_l` and its derivatives are at most `C_N l^{-N}(1+|q|)^{-N}`. So `∫|F_l - f_l| ≤ C/l`. And `Σ_l w_l f_l = J_0(k|x|) h(x)` with `h ≥ 0`, so the integral of its absolute value is `Σ_l w_l ∫|f_l|`. Since `∫|f_l|` lies between two positive multiples of `l^{1/2}`, `φ` is absolutely integrable exactly if `Σ w_l l^{1/2} < ∞`.
* *Stability.* `|T_l(X)| ≤ C ∫ u² ≤ C C_0 ∫|u| ≤ C' N` for `N` particles, by (1). The energy `-Σ_l w_l T_l` consists of the pair potential `φ = -2 Σ w_l F_l` and the terms `p = p'`, which are `-N Σ_l w_l F_l(0)`. So the hard core and `φ` together are stable. (`φ` alone is not: `φ(0) < 0`, and many particles could sit in one place.) For the energy `-tN - Σ_l w_l T_l` the activity in the usual sense is `exp(t + Σ_l w_l F_l(0))`.

All this holds on a torus `Λ` too, where the integral over `r` still runs over the plane: `|T_l| ≤ C|Λ|`.

## 3. The outer field and Gibbs states

For a translation-invariant state `μ` with the hard core let `S_μ` be the spectral measure of the particles: `E|Σ_{p∈X} h(p)|² = ∫ |ĥ|² dS_μ` for Schwartz functions `h`. By the hard core every disk of radius 1 has at most the mass `C`, for all `μ`.

*(a) The field depends only on `φ`.* `φ̂ = -2 Σ_l w_l ĝ² f̂_l` converges uniformly. It is continuous and has bounded support. So the Fourier transform of `φ(x) κ(x/R)` converges to `φ̂` uniformly, and far from the ring it is at most `C_N R^{-N} (1+|q|)^{-N}`. Hence `Σ_p φ(x-p) κ((x-p)/R)` and its derivatives in `x` converge in `L²(μ)`, and so does the supremum over a bounded set (Sobolev). The limit does not depend on `κ`, and the convergence is uniform in `μ`. The finitely many particles in `D` may be left out. This gives `V_D`.

The error at the cut-off `R` is at most some `e(R) → 0` that does not depend on `μ`. Choose `R_1 < R_2 < ...` with `Σ_j e(R_j) < ∞`. Let `Ω_0` be the set of all configurations with the hard core for which the sums with `R = R_j` converge for `j → ∞`, uniformly on bounded sets. It has probability 1 in every `μ`, and it does not change when finitely many particles or the origin are changed. On `Ω_0` the conditional laws are defined for every bounded `D`. For two regions, one inside the other, they are consistent, since the two fields differ by a finite sum.

*(b) Uniform tails.* The part of the field that comes from one `T_l` is `-2 g * f_l * u`. By (1) its square mean is at most `4 ∫ ĝ² (ĝ f̂_l)² dS_μ ≤ C`. The same holds for the derivatives, for the supremum over a bounded set, and on every torus. So the terms with `l > L` have together an `L²` norm of at most `C Σ_{l>L} w_l`, uniformly in the state and the torus. In the same way the fields for two weights `w`, `w'` differ in this norm by at most `C Σ|w_l - w'_l|`.

*(c) Limits of Gibbs states are Gibbs states.* The conditional expectation of a bounded function of the particles in `D` depends on the outer field in a Lipschitz way: its derivative in the field is a covariance, and the number of particles in `D` is bounded. If only the terms `l ≤ L` are kept, it is a continuous function of the particles outside, except where one of them lies on the edge of `D`. In a translation-invariant state this has probability 0. On a torus `Λ` the particles in `D` also feel periodic images of themselves and of each other. The periodic version of `F_l` is `|Λ|^{-1}` times a sum of `ĝ² f̂_l` over at most `C|Λ|` wave vectors of the ring, so it is bounded, uniformly in `l` and `Λ`. Hence the images contribute at most `C Σ_{l>L} w_l` for the terms `l > L`, and for fixed `l` their contribution goes to 0 when the torus grows. So let `μ_m → μ` be translation-invariant Gibbs states on growing tori, or in the plane, whose activities converge and whose weights converge in `ℓ^1`. In the equation between `μ_m` and its conditional laws cut at `L`, let `m → ∞` and then `L → ∞`. By (b) the errors go to 0.

*(d) Conditioning.* An event that does not change when finitely many particles are changed can be put in as a condition: the conditional laws stay the same. So the ergodic components of a translation-invariant Gibbs state are Gibbs states. By (a) all conditional laws belong to one consistent family on `Ω_0`, so the decomposition into pure phases is the usual one.

## 4. The tangent

As in section 4 of [T], with one more coordinate `t` for the density. Let `T_l(μ) = E_μ ∫ f_l(r) u(0) u(r) dr` be the mean per area and `n(μ)` the density. Let `Q(t,w)` be the limit of the logarithm of the partition function per area for the energy `-tN - Σ w_l T_l`, along a subsequence of tori with periods in `Γ`. `Q` is convex and Lipschitz in the norm `|t| + Σ|w_l|`. Jensen's inequality for `ν` gives

    Q(t,w) ≥ const + t n_0 + Σ_l w_l T_l(ν).

Let `ε > 0`. Ekeland's principle on the closed cone of all `t ≥ 0`, `w ≥ 0` gives a point `(t,w)` of the cone at which `Q(t',w') - Q(t,w) ≥ (t'-t) n_0 + Σ (w'_l - w_l) T_l(ν) - ε(|t'-t| + Σ|w'_l - w_l|)` for all `(t',w')` in the cone. Steps 1 and 2 of [T] then give a translation-invariant Gibbs state `μ` for `(t,w)` with

**(2)** `n(μ) ≥ n_0 - ε`  and  `T_l(μ) ≥ T_l(ν) - ε` for all `l` at once.

The only change: [T] uses there that the energy of one particle converges uniformly. Here section 3 (c) takes its place.

*The limit `l → ∞`.* Let `U` be the part of `u` whose spectrum lies exactly on the circle `|q| = k`. Since `T_l(μ) = ∫ ĝ² f̂_l dS_μ`, (1) gives `T_l(μ) → E_μ|U|²`. For `ν` the limit is `6 (n_0 b)²`. So

**(3)** `E_μ|U|² ≥ 6 (n_0 b)² - ε`.

## 5. Close packing, and waves that cross

**Close packing.** *For every `η > 0` there is `s_0 > 1` such that for `1 < s < s_0` and `ε = s - 1` every `μ` with (2) satisfies `E_μ u³ ≥ 12D³ - η` and `E_μ|u-U|² ≤ η`.*

*Proof.* Let `s → 1`. Every limit `μ_*` of such states has the density `D`. It is saturated: no further point fits in, since otherwise one could add points, one in each cell of a large square grid with a random shift wherever there is room away from the edge of the cell, and get an invariant state with a larger density. So its Delaunay triangles have circumradius below 1 and sides at least 1. Their angles are then larger than 30 degrees, the largest one lies between 60 and 120, and the area is at least `√3/4`, with equality only for three sides 1. There are two triangles for each point, so the mean area is `1/(2D) = √3/4`. Hence all sides are 1, and `μ_*` is a mixture of closest packings. For these `u` is the sum of six waves of strength `D`, so `E u² = 6D²` and `E u³ = 12D³`; there are 12 ordered triples of the six shortest dual vectors with sum 0. So `E_μ u² → 6D²` and `E_μ u³ → 12D³`. By (3), `E_μ|u-U|² = E_μ u² - E_μ|U|²` is at most `6D² - 6D² + o(1)`. ∎

*One ergodic component.* `E_ω u³ ≤ C_0³` for each ergodic component `ω` of `μ`. So for small `η` those with `E_ω u³ ≥ 11D³` have a total weight of at least `D³/(2C_0³)`. Those with `E_ω|u-U|² > √η` have a weight below `√η`. So for small `η` there is an ergodic Gibbs state `ω` with

**(4)** `E_ω u³ ≥ 11D³`  and  `σ² := E_ω|u-U|² ≤ √η`.

**Lemma (waves that cross).** *Let `A(x)`, `B(x)` be stationary fields in `L²(ω)` whose spectra lie in two arcs of the circle `|q| = k`, such that each direction in the first and each in the second differ by between 100 and 140 degrees. Then `E|A(x)B(y)|² ≤ C E|A|² E|B|²` for all `x`, `y`.*

*Proof.* Let `ψ` be a Schwartz function with `|ψ| ≥ 1` on the unit disk whose Fourier transform has bounded support, and `ψ_l(x) = ψ(x/l)`. For almost every sample the Fourier transform of `A` lives on the first arc, as one tests with countably many functions, and that of `B(· + y - x)` on the second. So those of `ψ_l A` and `ψ_l B(· + y - x)` live within `C/l` of the arcs. Consider their convolution at a point `ξ`. By the Cauchy-Schwarz inequality its square is at most the convolution of the squares times the area of the set of all `q` within `C/l` of the first arc for which `ξ - q` is within `C/l` of the second. The two strips cross at an angle of at least 40 degrees, so this area is at most `C l^{-2}`. Hence

    ∫ |ψ_l A|² |ψ_l B(· + y - x)|² ≤ C l^{-2} ∫ |ψ_l A|² ∫ |ψ_l B(· + y - x)|².

Divide by `l²` and let `l → ∞`. By the ergodic theorem the right side tends to a constant times `E|A|² E|B|²`, and the left side is in the limit at least `π E|A(0)B(y-x)|²`. Here the theorem is used for a function `≥ 0`, which need not be known to be integrable. ∎

For arcs that do not cross this proof gives nothing, and we do not need them.

## 6. From small triangles to large ones

We work in `ω`. All errors are at most `Cσ`, **uniformly in the three places `x_0`, `x_1`, `x_2`**. Split the circle into 360 arcs and let `U = Σ U_i` be the parts of `U` that belong to them.

1. `E u(x_0)u(x_1)u(x_2) = E U(x_0)U(x_1)u(x_2)` up to such an error. We replace one factor after the other; beside the difference there is one more factor in `L²` at most, and the others are bounded.
2. `E U_i(x_0)U_j(x_1)u(x_2) = 0` unless vectors from the arcs `i` and `j` and one from the ring can have the sum 0. Then all directions in the two arcs differ by between 100 and 140 degrees. Call such pairs `(i,j)` crossing.
3. For crossing pairs the product `U_i(x_0)U_j(x_1)` is in `L²`, by the lemma. So here `u(x_2)` may be replaced by `U(x_2)`. Let `G(x_0,x_1,x_2)` be the sum of `E U_i(x_0)U_j(x_1)U(x_2)` over all crossing pairs. It is bounded, and

       E u(x_0)u(x_1)u(x_2) = G(x_0,x_1,x_2) + O(σ).

4. `G` does not change under a common shift, and it solves `(Δ + k²)G = 0` in each of its three variables, because `U` and the `U_i` do. So its Fourier transform is annihilated by three functions, `|K_0|² - k²`, `|K_1|² - k²` and `|K_0+K_1|² - k²`, and lives where `K_0 + K_1 + K_2 = 0` and `|K_0| = |K_1| = |K_0+K_1| = k`. At each solution `K_0` and `K_1` are linearly independent, so the gradients of these three functions are independent, and the Fourier transform of `G` has no derivatives across the set of solutions. This set consists of two disjoint closed curves, `(K, R²K, R⁴K)` and `(K, R⁴K, R²K)`. So `G = G_1 + G_2` with bounded `G_1`, `G_2`, where

       G_1 depends only on  x_0 + R^{-2}x_1 + R^{-4}x_2,      G_2 only on  x_0 + R^{2}x_1 + R^{4}x_2.

   Exchanging `x_0` and `x_1` keeps `G` and exchanges the two curves. So `G_1(0,0,0) = G_2(0,0,0) = G(0,0,0)/2`.
5. Now take the corners `0`, `r`, `Rr` of an equilateral triangle. Since `R²r + R⁴Rr = R²(1+R³)r = 0`,

       G_2(0, r, Rr) = G_2(0,0,0)      for every r.

   `G_1(0, r, Rr)` depends on `R^{-2}r + R^{-3}r = (R^{-2} - 1)r`, a vector of length `√3|r|`. So as a function of `r` it is bounded, with all wave vectors of length `√3k`. Its mean over large disks tends to 0.

Hence the limit of the means of `E u(0)u(r)u(Rr)` over the disks `|r| ≤ l` satisfies

**(5)** `lim_l mean_{|r|≤l} E_ω u(0)u(r)u(Rr) ≥ (1/2) E_ω u³ - Cσ ≥ 5D³`  if `η` is small.

*Check.* In a closest packing with a uniform shift `E u³ = 12D³`, and the limit is `6D³`.

## 7. The crystal

By the lemma in section 3 of [T] the limit in (5) is `Σ_K M_K M_{R²K} M_{R⁴K}`. Here `M_K` is the limit of the means of `u(x)e^{-iK·x}` over large disks. `|M_K|` is constant and at most `C_0`. The waves with `|K| ≠ k` belong to `u - U`, so together they contribute at most `C_0 Σ_{|K|≠k} |M_K|² ≤ C_0 σ²`. If `η` is small this is less than `5D³`. So there is a `K` with `|K| = k` exactly for which `M_K`, `M_{R²K}` and `M_{R⁴K}` are all not 0.

The rest is section 5 of [T]. The phases of `M_K` and `M_{R²K}` are together uniform. Let `A_0` be the event that both lie in `[0, π/2)`. It has probability 1/16 and does not notice changes in bounded sets. So `P = ω( · | A_0)` is a Gibbs state by section 3 (d), and `P ≤ 16 ω`. The Fourier coefficients of its density at `K` and `R²K` are not 0. A shift by `v` keeps `P` exactly if `K·v` and `R²K·v` lie in `2πℤ`. These `v` form the triangular lattice with spacing `4π/(√3k) = s`. The statement on pure phases follows as in [T]. ∎

## 8. Which hypothesis of the theorem against crystals fails

T. Richthammer (arXiv:0706.3637, Theorem 2 with Lemma 1 there) proves that all Gibbs states in the plane are translation invariant under certain conditions. It is sufficient that the potential is smooth outside its hard core with second derivatives `∂_1²φ`, `∂_2²φ ≤ ψ` with a bounded function `ψ ≥ 0` for which `∫ ψ(x)|x|² dx < ∞` (the bound is asked at all points within distance 1 of `x` in the direction of the derivative, which only changes constants here), that the outer fields are well defined, and that the correlation functions are bounded by powers.

*Such a `ψ` exists for `φ` exactly if `Σ_l w_l l^{5/2} < ∞`.*

* *If the sum is finite.* The second derivatives of `F_l` have the same bounds as `F_l` in section 2. So one can take `ψ(x) = C (1+r)^{-1/2} Σ_{l ≥ r/2} w_l/l + C_N (1+r)^{-N}` with `r = |x|`. Its second moment is at most `C + C Σ_l (w_l/l) ∫_0^{2l} r^{5/2} dr`, and that is at most `C + C Σ_l w_l l^{5/2}`.
* *If the sum is infinite.* Let `ψ` be such a bound. Then `Δφ ≤ 2ψ`. The functions `F_l - f_l` contribute only a finite amount to `∫|Δφ||x|² dx`, by section 2. The rest of `φ` is `-2J_0(kr)h(r)`, and `Δ(-2J_0(kr)h) = 2k²J_0(kr)h + e` with `|e| ≤ C r^{-1/2} Σ_{l ≥ r} w_l l^{-2}` for `r ≥ 1`. Integrate over the set of all `x` with `1 ≤ |x| ≤ ρ` and `J_0(kr) ≥ c r^{-1/2}`, which contains a fixed share of each period. Let `m_l(ρ) = l^{-1} ∫_1^{min(l,ρ)} r^{5/2} dr`. Since `a` is positive near 0, the first term gives at least `c' Σ_l w_l m_l(ρ) - C`, and `e` gives at most `C Σ_l w_l m_l(ρ)/l`. For large `l` this is less than half of the first, and the finitely many other `l` give a bounded amount. So `∫ψ(x)|x|² dx ≥ (c'/4) Σ_l w_l m_l(ρ) - C`, which tends to infinity with `ρ`.

If the sum were finite for the weights of our theorem, `φ` would be absolutely integrable, the outer fields would converge absolutely and be bounded, and all hypotheses would hold. Then there would be no crystal. So for these weights the sum is infinite, and no such `ψ` exists. If `φ` is not absolutely integrable, the outer fields need not be well defined in the sense of that theorem either. An absolutely integrable potential of this kind with a crystal would need `Σ w_l l^{1/2} < ∞` and `Σ w_l l^{5/2} = ∞`. These two do not contradict each other, so the theorem does not exclude it.
