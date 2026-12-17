---
rg: 2
id: one-city-wins-when-size-beats-distance-proof
kind: route
title: "Run two copies from the same state: near an unstable balance their difference grows; and the border of the smallest city, seen from the city, has enough energy to make every balance unstable"
target: one-city-wins-when-size-beats-distance
requires: [spatial-city-growth-has-the-predicted-phases]
---

Notation as in `spatial-city-growth-has-the-predicted-phases-proof` (quoted as [P]): `γ = dα/β > 1`, `a_i` the volume of the sphere of city `i`, `z_i = N_i/t`, `p_i` the probability to get the next arrival. Further `μ = max(1-α, 0)`. `c > 0` is a small and `C` a large constant that may change from line to line. In sections 1 to 5 `d ≥ 2`.

## 1. The field and its derivative

Let `F` be a finite set of cities at different points `x_i ∈ Q`, `|F| ≥ 2`, and `Δ` the open simplex of shares `z = (z_i)_(i ∈ F)`. Let `S_i(z)` be the spheres when only the cities of `F` exist, and `X_i(z) = |S_i(z)| - z_i`.

**Lemma 1.** `X` is `C^1` on `Δ`. For a tangent vector `v` (`Σ v_i = 0`) put `δ_i = v_i/z_i`. Then `(DX(z)v)_i = (α/β) Σ_j g_ij(z)(δ_i-δ_j) - v_i`, with `g_ij = ∫_(Γ_ij) |y-x_i||y-x_j|/|x_i-x_j|`. At a zero of `X`, `DX` is self-adjoint for the scalar product `<v,w> = Σ v_i w_i/z_i`, and

`(1.1)  <DX v, v> = (α/β) Σ_(i<j) g_ij (δ_i-δ_j)^2 - Σ z_i δ_i^2`.

*Proof.* The spheres of `i` and `j` are separated by the level set `u_ij = (α/β) log(z_i/z_j)` of `u_ij = log|y-x_i| - log|y-x_j|`, and `|∇u_ij| = |x_i-x_j|/(|y-x_i||y-x_j|)`. So the coarea formula gives the derivative of the volume. The integrals `g_ij` are continuous in `z`, by dominated convergence, if almost no point of a level set of `u_ij` lies on a level set of `u_ik`, `k ≠ j`, or on the boundary of `Q`. The level set is a sphere (or a hyperplane) for which `x_j` is the mirror image of `x_i` under inversion (or reflection). So the sets for `j` and `k` are different, and meet in a set of dimension at most `d-2`. A hyperplane of this kind separates `x_i` and `x_j` strictly, so it does not contain a face of `Q`; a sphere does not contain one either, as `d ≥ 2`. (1.1) and the symmetry follow by inserting. QED

So "unstable" on the claim page means: `DX(X)` has a positive eigenvalue. (Adding a constant to all `δ_i` changes neither side of the condition there; choose it with `Σ X_i δ_i = 0`.)

For `d = 1` the lemma is false: a level set consists of at most two points, and `g_ij` jumps when one of them leaves `Q` or meets a third sphere.

**Good balls.** Let `e ∈ Δ` be an unstable equilibrium and `J = DX(e)`, with largest eigenvalue `λ > 0` and eigenspace `E_+`, and next eigenvalue `λ' < λ` (none if `E_+` is everything). Let `η = min(λ, λ-λ')/100`. By continuity there is a closed ball `B ⊂ Δ` about `e` with `|DX(z) - J| ≤ η` on `B`, in the norm of `<,>_e`. The interiors of these balls cover the set of all unstable equilibria, so countably many of them do.

## 2. What has to be excluded

Fix `ε > 0` with `2ε < min(γ/2, γ-μ)`. By part 3 of the theorem and the proof in [P, section 6], almost surely there are a finite set `F` and numbers `c > 0`, `j`, `C'` such that for each `H` and all large `t`:

* (R1) the normalized shares `z̄ = (N_i/Σ_F N_k)_(i ∈ F)` converge to a point of `Δ`;
* (R2) all cities outside `F` have at most `j` inhabitants, and their number is at most `t^(1-c)`;
* (R3) `I(y,t) ≥ t^α/C'` for all `y`; the spheres of the cities outside `F` have total volume at most `t^(-c)`;
* (R4) for `i ≠ k` in `F` and `-H ≤ s_1 ≤ s_2 ≤ H`, the strip `T = {y ∈ Q : s_1 ≤ u_ik(y) ≤ s_2}` contains at most `t^ε (1 + t^μ |T|)` cities outside `F`.

*For (R2).* By Step 3 of [P, section 6] there is one number `j` such that all cities except a finite set `F_0 ⊃ F` never reach size `j`, and `M(t) ≤ t^(1-c)`. It remains to bound the finitely many cities `i ∈ F_0 \ F`. For them `z_i ≤ t^(-c)` (Step 4) and `a_i ≤ C z_i^γ`. The conditional expectation of the increase of `log N_i` is at most `a_i/N_i ≤ C N_i^(γ-1) t^(-γ) ≤ C t^(-1-c(γ-1))`. The sum over `t` is finite. So `log N_i` converges, and `N_i` is bounded. Now enlarge `j`.

*For (R4).* Take a pair of cities, and a time from which on both exist and (R3) holds. (Stop when (R3) fails.) From then on the density of foundings at time `s` is at most `C' s^(-α)`. So the expected numbers of foundings in a strip `T` add up to at most `C t^μ (1 + log t)|T|`. By (0.1) of [P] with `λ` a large multiple of `log t`, almost surely for large `t` at most twice this number plus `C log t` cities are founded in `T`, for all strips whose levels are multiples of `1/t`. For a general strip round the levels outwards. By the coarea formula this adds at most `C/t` to `|T|`, and `t^μ/t ≤ 1`. The finitely many earlier cities and the logarithms are absorbed by `t^ε`.

Suppose that with positive probability the limit is unstable. Choose `t_0` such that with positive probability the limit is unstable and all cities of `F` exist at time `t_0`. Then fix a state at time `t_0` from which this has positive probability. Now the positions of these cities are fixed, and `F`, the good ball `B`, and (rational) `c, C'` and `j` run through a countable set. `H` is chosen for `B`: larger by 1 than all levels `(α/β)|log(z_i/z_k)|`, `z ∈ B`. So for one choice, with positive probability the following event happens for some `t ≥ t_0`:

`R_t`: for all `s ≥ t`, `z̄(s) ∈ B` and (R2), (R3), (R4) hold at time `s`.

The events `R_t` increase with `t`; let `R` be their union. On `R_s` we have `P(R_t | F_t) ≥ P(R_s | F_t) -> 1` as `t -> ∞`. So the following proposition implies `P(R) = 0` and proves part 1.

**Proposition 2.** There are `c_0 > 0` and `t_1` such that `P(R_t | F_t) ≤ 1 - c_0` for all `t ≥ t_1`.

## 3. The coupling

Fix `t` and the state at time `t`. We construct two copies of the process from this state on, on one probability space. Let `σ` be the first time at which one of them violates the conditions in `R_t`. All estimates below are for times before `σ`. Upper indices 1, 2 denote the copies.

A city outside `F` is *matched* if it was founded in both copies at the same time and place (or existed at time `t`) and has the same size in both; let `W(s)` be the number of all others. Let `δ(s) = z̄^2(s) - z̄^1(s)`.

**The difference of the laws of the next step.** The populations of the cities of `F` in the two copies differ by factors `1 + O(|δ| + W/s)`, because the numbers of people outside `F` differ by at most `2jW`.

*(a)* The laws of the outcomes "an arrival joins a certain city outside `F`" and "it founds a city at `y`" differ in total variation by at most

`(3.1)  C s^(-c) |δ| + C W s^(-c)/s + C W s^(-γ)`.

Indeed, a matched city `i` outside `F` has a border with a city `k` of `F` where `|y-x_i|/|y-x_k|` is a small constant. If the ratio of the two influences changes by a factor `1+ε'`, its sphere changes on a set of volume at most `Cε'` times its volume in the absence of the other small cities, which is at most `C (j/s)^γ`. The sum of these is at most `C ε' s^(1-c-γ)`. An unmatched city occupies at most `C (j/s)^γ`. The density `1/(1+I)` is at most `C s^(-α)`, and it changes by a factor `1 + O(|δ| + W/s)`, except on the spheres of the unmatched cities.

*(b)* For `i ∈ F`: `p_i^2 - p_i^1 = |S_i(z̄^2)| - |S_i(z̄^1)|` up to an error (3.1). By Lemma 1 this difference is at most `C(|δ| + W/s)`.

To see this, let `K^1, K^2` be the unions of the spheres of the cities outside `F` in the two copies. Up to foundings, `p_i` is the volume of `S_i(z̄) \ K`. (The density of foundings is at most `C s^(-α)`, and it and the region change by `O(|δ| + W/s)` up to (3.1). So the foundings contribute an error within (3.1) if `c ≤ α`.) So besides the errors in (a), which also bound the volume where `K^1` and `K^2` differ, there is the volume of the part of `K^1` where `S_i(z̄^1)` and `S_i(z̄^2)` differ. This part lies in the union, over the other cities `k ∈ F`, of the sets `K^1 ∩ T`, where `T` is the strip of `u_ik` between the levels `(α/β) log(z̄_i/z̄_k)` of the two copies. Its width in the levels is `w ≤ C|δ|`. We show

`(3.2)  |K^1 ∩ T| ≤ C s^(-ε) w`.

A city outside `F` lies in its own sphere, and this sphere has diameter at most `r = C s^(-α/β)`; so `r^d = C s^(-γ)`. On the strips with bounded levels `|∇u_ik|` is bounded. So the spheres that meet `T` belong to cities in a strip whose levels are wider by `Cr`, of volume at most `C(w+r)`. By (R4) there are at most `C s^ε (1 + s^μ (w+r))` of them. Each covers at most `C min(w r^(d-1), r^d)` of `T`, by the coarea formula. Together they cover at most

`C s^ε (w r^(d-1) + s^μ w r^d + s^μ r · w r^(d-1)) ≤ C s^ε w (s^(-γ(d-1)/d) + s^(μ-γ)) ≤ C s^(-ε) w`,

by the choice of `ε`, since `d ≥ 2`. So this part of the error is within (3.1) if `c ≤ ε`.

*Remark.* For `γ ≥ 3/2` (for `d = 2` this is `β ≤ 4α/3`) condition (R4) is not needed. All of `K^1` has volume at most `C s^(1-c-γ) ≤ C s^(-1/2-c)`. In section 4 this adds up to `o(t^(1/2))`, and in section 5 it is at most `C s^(-c)|δ|`, because there `|δ| ≥ c s^(-1/2)`.

**Phase I, times `s ∈ [t,(1+κ)t)`**, `κ > 0` small. The outcomes of (a) are coupled as well as possible; given that this does not give a common outcome, both copies draw independently from what is left of their laws.

**Phase II, times `s ≥ (1+κ)t`.** All outcomes are coupled as well as possible.

In both phases the probability that `W` increases in one step (by at most 2) is at most twice (3.1).

## 4. Phase I

We have `E|δ(s)|^2 ≤ C/t` and `E W(s)^2 ≤ C t^(1-2c)` in phase I. Indeed, the sum of the martingale differences of `s δ(s)` has variance at most `C(s-t)`, and the drift is `O(|δ| + W/s)`. Let `A` be the sum of the conditional probabilities that `W` increases. Then `E W^2 ≤ C (E A + E A^2)`, and (3.1) bounds both. Use Cauchy's and Gronwall's inequalities for both quantities together. So `E W ≤ C t^(1/2-c)` at the end of phase I. (Take the constant `c` in (R2), (R3) less than `1/4`.)

Let `t' = (1+κ)t`. The martingale part of `s δ(s)` is, up to errors that are small against `t^(1/2)`, the sum of the vectors `e_(I^2) - e_(I^1)`, where `I^1, I^2` are independent choices of a city of `F` with probabilities near `|S_i(z̄)|`. During phase I `z̄` moves by at most `Cκ`. So the conditional covariance of the increments is, up to `Cκ + o(1)`, the constant matrix `2(diag(π) - π π^T)` with `π_i = |S_i(z̄(t))|`. On tangent vectors it is bounded below, since the `|S_i|` are bounded below on `B`. The drift contributes at most `Cκ` times the size of the martingale part. By the central limit theorem for martingales the law of `(t/κ)^(1/2) δ(t')` is therefore close to a nondegenerate normal law on the tangent space, for small `κ` and large `t`, uniformly in the state at time `t`. (If `σ < t'`, continue the sums in any way that keeps these bounds.)

Write `δ = x + y` with `x ∈ E_+` and `y` orthogonal to `E_+` for `<,>_e`. We conclude: there is `c_1 > 0` such that for large `t`, with probability at least `c_1`,

`(4.1)  σ < t'`,  or  `|y(t')| ≤ |x(t')|/2`, `|x(t')| ≥ c_1 t^(-1/2)`, `W(t') ≤ t^(1/2-c/2)`.

## 5. Phase II

Start from (4.1). By (b), the convexity of `B`, and `|DX - J| ≤ η` on `B`,

`(5.1)  E[δ(s+1) - δ(s) | F_s] = (1/s)(Jδ + ρ)`,  `|ρ| ≤ η|δ| + C (s^(-c)|δ| + W/s + W s^(-γ))`.

Suppose first there is no noise and `W ≤ s^(1-c')|δ|`, `c' > 0` small. With the time `log s` we then have `|x|' ≥ (λ-2η)|x| - 2η|y|` and `|y|' ≤ (λ'+2η)|y| + 2η|x|` for large `s`. Because `λ - λ' ≥ 100η`, the cone `|y| ≤ |x|` is not left, and there `|x|' ≥ (λ/2)|x|`. So `|x(s)| ≥ (s/t')^(λ/2) |x(t')|`, up to the time `σ`.

*The noise.* In phase II the copies have different outcomes with probability at most `C(|δ| + W/s + W s^(-γ)) ≤ C|δ|`, and then `δ` changes by at most `C/s`. In a block `[s,2s]` in which `|δ|` is of order `D`, this gives the martingale part a variance of at most `C D/s` and jumps of at most `C/s`. If both copies have the same outcome, `δ` changes by at most `C(|δ|/s + W/s^2) ≤ C D/s`; over the block this adds a variance of at most `C D^2/s ≤ C D/s`. By Freedman's inequality the martingale part is at most `(D/s)^(1/2) s^(1/16)`, outside an event of probability `exp(-s^c)`. We have `D ≥ c s^(-1/2)`: this is true at time `t'`, and `|δ|` grows. So the noise relative to `D` is at most `C s^(-1/2+1/16+1/4) ≤ s^(-1/8)`. The sum over the blocks `s = 2^k t'` is as small as we like for large `t`.

*The unmatched cities.* By (3.1) and [P, (0.1)], outside an event of probability `exp(-s^c)`, the increase of `W` in a block is at most `C s^(1-c)D + C W s^(-c) + C W s^(1-γ) + s^(c/4)`. Since `D ≥ c s^(-1/2)` does not decrease from block to block, and the factors `1 + C s^(-c) + C s^(1-γ)` have a bounded product, induction over the blocks gives `W(s) ≤ s^(1-c')|δ(s)|` for a small `c' > 0`; at time `t'` this holds by (4.1), if `c' < c/2`.

So from (4.1) on, with probability tending to 1 as `t -> ∞`, the difference stays in the cone and grows at least like `s^(λ/4)`, as long as both copies satisfy the conditions of `R_t`. This cannot go on for ever, since `|δ|` is at most the diameter of `B`. Therefore `P(σ < ∞) ≥ c_1/2` for large `t`. On the other hand each copy has the law of the process given `F_t`, so `P(σ < ∞) ≤ 2(1 - P(R_t | F_t))`. This proves Proposition 2 with `c_0 = c_1/4`, and part 1. QED

## 6. The smallest city: part 2

Let `d = 2`, let all cities lie in the open square (almost surely they do), and let `X` be an equilibrium with support `F`, `|F| ≥ 2`. Let `i` be a city with the smallest share, `x = x_i`, `S = S_i`, `a = X_i = |S| ≤ 1/2`. For the test numbers `δ_i = 1`, `δ_j = 0` (`j ≠ i`), `X` is unstable if

`(6.1)  (α/β) g > a(1-a)`,  `g = Σ_j g_ij = Σ_j ∫_(Γ_ij) 1/|∇u_ij|`.

*The sphere is convex.* It is the intersection of `Q` with the sets `{|y-x| ≤ ρ_j |y-x_j|}`, `ρ_j = (X_i/X_j)^(α/β) ≤ 1`, which are discs or half planes.

**The border seen from the city.** Let `Γ` be the border of `S` inside the open square, `n` its outer normal, and `r(φ)` the distance from `x` to the border of `S` in the direction `φ`. On `Γ_ij` with `ρ = ρ_j < 1`, a part of a circle with centre `c` and radius `R`, we have `x = c + ρR e` with a unit vector `e`. If `ψ` is the angle between `y-c` and `e`, then

`|∇u_ij| = (1-ρ^2) R/|y-x|^2`,  `(y-x)·n = (1 - ρ cos ψ) R ≥ (1-ρ) R`.

So `|∇u_ij| ≤ (1+ρ) (y-x)·n/|y-x|^2 ≤ 2 (y-x)·n/|y-x|^2`; for `ρ = 1` the two ends are equal. Since `ds = (r^2+r'^2)^(1/2) dφ` and `(y-x)·n = r^2 (r^2+r'^2)^(-1/2)`,

`(6.2)  g ≥ I/2`,  `I = ∫_Γ (r^2 + r'^2) dφ`.

We show

`(6.3)  I > a(1-a)`.

Then for `β ≤ α/2` we have `(α/β) g ≥ I > a(1-a)`, so `X` is unstable.

**Two bounds.** Let an arc of `Γ` be seen from `x` under the angle `Φ`, let `l` be its length and `r_1, r_2` the distances of its ends from `x`. By Cauchy's inequality

`(6.4)  ∫ (r^2+r'^2) dφ ≥ l^2/Φ`,

and in the same way for several arcs together. For `k > 0`

`(6.5)  ∫ (k^2 r^2 + r'^2) dφ ≥ K (r_1^2+r_2^2) - 2s r_1 r_2`,  `K = k coth(kΦ)`,  `s = k/sinh(kΦ)`,

because the minimum for given ends is attained by the solution of `r'' = k^2 r`. Note `K^2 - s^2 = k^2` and `K - s = k tanh(kΦ/2)`.

We prove (6.3) according to the sides of `Q` that `S` touches. A side counts as touched if `S` meets it in a segment of positive length; single points of contact do not matter for the integrals.

*No side.* `I ≥ ∫ r^2 dφ = 2a`.

*One side.* `Γ` is one arc. Let `α_1, α_2` be the angles at `x` between the normal to this side and the directions to the two ends. Then `Φ = 2π - α_1 - α_2 > π` and `2a = ∫_Γ r^2 dφ + (r_1^2 sin 2α_1 + r_2^2 sin 2α_2)/2`. With `k^2 = 1/2` in (6.5), `I - a ≥ (K-1/4)(r_1^2+r_2^2) - 2s r_1 r_2 > 0`, because `K - s > k tanh(kπ/2) > 1/2`.

*Two sides with a common corner `O`.* If `O` is not in `S`, one arc of `Γ` cuts it off. Add to `S` the piece between this arc and `O`. The set stays convex, `a` increases and `I` decreases. So let `O ∈ S`; we show `I > a`. Now `Γ` is one arc. Let `p, q` be the distances of `x` from the two sides, and `α_1, α_2 ∈ (-π/2, π/2)` the angles at `x` between the normals to the sides and the directions to the ends of `Γ`, positive in the direction away from `O`. So `p = r_1 cos α_1`, `q = r_2 cos α_2`, and `S` occupies the lengths `q + r_1 sin α_1` and `p + r_2 sin α_2` of the two sides. Let `σ = α_1 + α_2`. Then `Φ = 3π/2 - σ`, which lies between `π/2` and `2π`, and

`2a = ∫_Γ r^2 dφ + 2 r_1 r_2 cos α_1 cos α_2 + (r_1^2 sin 2α_1 + r_2^2 sin 2α_2)/2`.

With `k^2 = 1/2` in (6.5)

`I - a ≥ (K - sin(2α_1)/4) r_1^2 + (K - sin(2α_2)/4) r_2^2 - (2s + cos α_1 cos α_2) r_1 r_2`.

The coefficients of the squares are positive, since `K > k > 1/4`. So we need that the determinant of this form is positive. With `w = cos(α_1-α_2)` it is

`T(w) = K^2 - (w/2) K sin σ - (cos^2 σ)/16 - (s + (cos σ)/4)^2 - (w/2)(s + (cos σ)/4)`.

This is linear in `w`, and `-cos σ ≤ w ≤ 1` because `|α_1-α_2| ≤ π - |σ|`. So it is enough to look at the two ends.

`T(-cos σ) = K^2 - s^2 + (K/4) sin 2σ ≥ 1/2 - K/4 > 0`, since `K ≤ k coth(kπ/2) < 0.9`.

`T(1) = (K - (sin σ)/4)^2 - (s + 1/4 + (cos σ)/4)^2`. This is positive if `K - s > (1 + sin σ + cos σ)/4`, that is, if

`(6.6)  √2 tanh(Φ/(2√2)) > 1/2 + (√2/2) cos(σ - π/4)`.

The left side decreases in `σ`; the right side is largest at `σ = 45°` and decreases from there on. For `σ ≤ 45°` the left side is at least 1.248 and the right side at most 1.208. For larger `σ` compare the left side at the right end of an interval with the right side at its left end:

| `σ` | 45° to 60° | 60° to 72° | 72° to 90° | 90° to 120° | 120° to 180° |
|---|---|---|---|---|---|
| left side at least | 1.217 | 1.188 | 1.137 | 1.030 | 0.713 |
| right side at most | 1.208 | 1.184 | 1.131 | 1.001 | 0.684 |

*Two opposite sides, or three sides.* An arc of `Γ` connects two opposite sides. So `l ≥ 1`, and if `h` is the distance of `x` from one of these sides, `r_1^2+r_2^2 ≥ h^2+(1-h)^2 ≥ 1/2`. If `Φ ≤ 4`, then (6.4) gives `I ≥ l^2/4`, and `I ≥ 1/π` if `l = 1`, because then the arc is straight. If `Φ > 4`, then (6.5) with `k = 1` gives `I ≥ tanh(Φ/2)(r_1^2+r_2^2) > 0.96/2`. In all cases `I > 1/4 ≥ a(1-a)`.

*Four sides.* Each arc of `Γ` cuts off one corner. As `S` is convex, the piece cut off lies in the triangle spanned by the corner and the ends of the arc. So its area is at most `l^2/4`, `l` the length of the arc. The areas of the pieces add up to `1-a ≥ 1/2`. So the total length is at least `2 Σ (area)^(1/2) ≥ 2(1-a)^(1/2) ≥ √2`, and (6.4) for all arcs together gives `I ≥ 2/(2π) > 1/4 ≥ a(1-a)`.

This proves (6.3).

*Conclusion.* Since `β ≤ α/2 < 2α`, part 1 applies (and `γ ≥ 4`, so the remark in section 3 is enough): almost surely the limit has a support of one city, so `N_(1)(t)/t -> 1`. If `α > 1`, only finitely many cities are founded (A. Ferudun; also part 4 of the first page). Each city outside the support has a bounded population by section 2. So only finitely many people ever live outside the largest city. QED

*Other dimensions.* Let `d ≥ 2`. On `Γ_ij` we have `|y-x_i| ≤ |y-x_j|`, so `|x_i-x_j| ≤ 2|y-x_j|` and `g ≥ (1/2) ∫_Γ |y-x_i|`. The part of the border within `r` of `x_i` belongs to the border of a convex set in a ball of radius `r`, so its area is at most `C r^(d-1)`. If `L` is the area of `Γ`, this gives `g ≥ c L^(d/(d-1)) ≥ c a` by the relative isoperimetric inequality in the cube, and so a constant `c_d > 0`. For `d = 1` and two cities at `1/2 ± D/2` with equal shares, `Γ` is the point `1/2`. Near this equilibrium the derivative exists and (1.1) holds, with `g = D/4`, and `a(1-a) = 1/4`. The form is negative if `(α/β)D < 1`; so the balance is stable for `D < β/α`.

## 7. Two cities below `2/√3`: part 3

Let `d = 2`, `b = β/α` and `1.154 ≤ b < 2`. Let `ρ = 0.19`, `θ = 47°` and `e = (1,1)/√2`. For `R > 0` let

`c = (R cos θ, R cos θ)`, `x_1 = c + ρR e`, `x_2 = c + (R/ρ) e`.

The two points are mirror images of each other in the circle of centre `c` and radius `R`, and `{|y-x_1| ≤ ρ|y-x_2|}` is the disc `D(c,R)`. Let `R ≤ 0.227`. Then the points are in `Q`, since `R (cos θ + 1/(ρ√2)) ≤ 4.4037 R < 1`. The disc is cut by the left and the lower side of `Q` only, and it contains their corner, since `√2 cos θ < 1`. Its border `Γ` in `Q` is an arc, symmetric to the direction `e`, with half angle `Ψ = 3π/4 - θ = 88°`.

*Area.* `|D(c,R) ∩ Q| = A R^2` with `A = Ψ + cos^2 θ + sin θ cos θ = 2.4998` (a sector and two triangles).

*Border.* On `Γ` we have `|y-x_1||y-x_2|/|x_1-x_2| = |y-x_1|^2/(R(1-ρ^2))`. So `g_12 = G R^2` with `G = (2Ψ(1+ρ^2) - 4ρ sin Ψ)/(1-ρ^2) = 2.5139`.

*Equilibrium.* Define `a` by `a/(1-a) = ρ^b`, and `R` by `A R^2 = a`. With the shares `(a, 1-a)` the sphere of city 1 is `D(c,R) ∩ Q`, of area `a`. So this is an equilibrium. For `b ≥ 1.154` we have `ρ^b < 0.1472` and `R < 0.227`, as required.

*Stability.* Let `f(z)` be the area of the sphere of city 1 if the shares are `(z, 1-z)`. Then `f(a) = a`, and by Lemma 1 `f'(a) = g_12/(b a(1-a))`. This is less than 1, because

`g_12/(a(1-a)) = (G/A)(1+ρ^b) < 1.0057 · 1.1472 < 1.1538 < b`.

So `f(z) - z` changes its sign from + to - at `a`. This stays true for all positions near `x_1, x_2` in `Q`, with a zero near `a`. Now the argument of [P, section 9, "The random process"] applies with `a` in place of `1/2`: with positive probability the first arrival is near `x_1`, the second founds a city near `x_2`, and the others up to a late time `t_0` join these two so that the share of city 1 is as close to `a` as we like. From then on, with probability at least `1/2`, it stays in a small interval about `a`, and the later cities have a total share that tends to 0. This proves part 3. QED

*A remark on the border.* For two cities at `x_1, x_2` let `A(s)` be the area of `{y ∈ Q : |y-x_1| ≤ e^s |y-x_2|}`. By (1.1) an equilibrium with `s = (α/β) log(a/(1-a))` is stable exactly if `A'(s) < (β/α) A(s)(1-A(s))`. Take the same `ρ` and `θ` as above, `s = log ρ`, and let `R -> 0`. Then `A'(s)/(A(s)(1-A(s)))` tends to `G/A < 1.0057`. So the inequality `A' ≥ (2/√3) A(1-A)`, which would make `2/√3` the border for two cities, is false.
