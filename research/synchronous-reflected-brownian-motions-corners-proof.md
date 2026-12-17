---
rg: 2
id: synchronous-reflected-brownian-motions-corners-proof
kind: route
title: "Near a corner every scale costs a fixed share of the distance, and the short time when the two are close to the corner itself costs little"
target: synchronous-reflected-brownian-motions-corners
requires: [synchronous-reflected-brownian-motions-converge]
---

Notation as in the claim. "The first page" is the proof page of `synchronous-reflected-brownian-motions-converge`. `Z = Y - X`. A *corner* is a boundary point with angle `θ` other than `π`; a *joint* is a point with angle `π` where two `C^2` pieces meet. The boundary is `C^{1,1}` near a joint. Sections 0 to 3 prove part (b) of the claim, Section 4 part (a).

*The idea.* Near a corner a path runs from one side to the other at every scale, and each such passage multiplies the distance by about `|cos θ| < 1`. There are infinitely many scales, so the expected loss is infinite, and no inequality for the exponent is needed. The danger is that `Z` grows when both points are as near to the corner as to each other. This lasts for a geometric number of steps only.

`C, c` are positive constants that depend only on `D`. In Sections 0 to 3 `D` has at least one corner.

## 0. Preliminaries

**Corners and joints are not hit.** Let `c_0` be a corner or a joint and `ϱ = |X - c_0|`. On the two sides near `c_0` we have `|<x-c_0,n(x)>| ≤ C|x-c_0|^2`, since the sides are `C^2` and end at `c_0`. So near `c_0`

(1) `d log ϱ = dM + O(1) dL^X`, `dϱ^2 = 2<X-c_0,dB> + 2dt + O(ϱ^2) dL^X`,

with a local martingale `M`. If `ϱ` tended to `0` in finite time, `M` would tend to `-∞`, which a continuous local martingale does not do. The same holds for `Y`. Away from the corners strong existence and pathwise uniqueness are classical (Lions and Sznitman), so `X, Y` are defined for all times.

**Local time near a corner.** Let `b` be the unit vector along the bisector at `c_0`, pointing into `D`. Near `c_0`, `<b,n> ≥ c` on both sides. So `c(L^X_t - L^X_s) ≤ <b, X_t - X_s - (B_t - B_s)>` while `X` is near `c_0`. By (1), `ϱ` is up to a small error a Bessel process of dimension 2. Hence, for a path that starts at distance at most `R` from `c_0` and is stopped when it leaves a fixed small disc, `sup ϱ/R` and `L^X/R` up to time `TR^2` have exponential moments of every order, bounded in terms of `T`.

**Local time in `D`.** The boundary is Lipschitz, so the transition density `p_t(x,y)` is at most `C/t` for `t ≤ 1`, with Gaussian decay, and between two positive constants for `t` in a compact subset of `(0,∞)`. So `sup_x E_x L^X_h ≤ C√h`, and by the Markov property `L^X_τ` has exponential moments of every order, uniformly in the starting point.

**Growth.** `d|Z| ≤ dL^X + dL^Y` always. If `X` and `Y` are at distance at least `s` from all corners and `|Z| ≤ cs`, then `<w-z,n(z)> ≥ -C|w-z|^2` for the pairs that matter, and so, as in (5) of the first page,

(2) `d log|Z| ≤ C(dL^X + dL^Y)`.

**Small loss, large loss.** Lemma 2 of the first page holds for a starting point `x` that is not a corner or a joint: on `[0,τ]` the path of `X` has a positive distance from these points, so for large `j` only `C^2` pieces of the boundary matter. It also holds, with the same proof, if the domain varies with `j` and converges in `C^2` near the path: for `X^j` in `D_j` and `X` in the limit domain, `d|X^j - X|^2 ≤ (C|X^j - X|^2 + o(1))(dL^{X^j} + dL^X)`, so `X^j → X`.

## 1. The two processes get close

**Lemma 1.** For every `ε > 0`, almost surely `|Z_t| < ε` for some `t`.

(This lemma needs no corner. For polygons it is Lemma 3.3 of Burdzy and Chen (2002), for smooth domains Lemma 3.1 of Burdzy, Chen and Jones (2006). In both proofs `X` runs after `Y`, in the first one along a shortest line at the start and avoiding the tips, as here. Starting from a pair at the smallest possible distance makes the proof short.)

*Control.* Let `φ` be a polygonal path with `φ(0) = 0`, and let `x(t), y(t)` solve the Skorokhod problem in `D` for the drive `φ`. At almost every time `φ' = y' - η'`, where `η'` is the push and `<y',η'> = 0`. So `|φ'|^2 = |y'|^2 + |η'|^2`, hence `|y'| ≤ |φ'|`, and by Cauchy-Schwarz

(3) `(total push)^2 ≤ 2 length(φ)(length(φ) - length(y))`.

Also `<y',φ'> = |y'|^2 ≥ 0`. Call a corner with `θ > π` a *tip*. Let `𝓡` be the set of pairs in `D × D` that can be reached from the given pair in `D × D` by drives for which neither path meets a tip. Away from the tips `D` has exterior balls and interior cones, uniformly. Under these two conditions the solution is unique and depends continuously on the drive, in the uniform norm, and on the starting point (Y. Saisho, Probab. Theory Related Fields 74 (1987), 455-477; quoted after Theorem 2.2 of arXiv:1301.4023). A drive whose paths keep away from the tips has the same solutions in `D` with the tips rounded off, so there we may use this. Hence, by the support theorem for `B`, every neighbourhood of a pair in `𝓡` is reached with positive probability.

*The chase.* Let `d(x,y)` be the length of the shortest path from `x` to `y` in the closure of `D`. As `D` has no cusps, `d(x,y) ≤ C|x-y|`. Let `d_*` be the infimum of `d` on `𝓡` and suppose `d_* > 0`. Take pairs `(x_n,y_n)` in `𝓡` with `d(x_n,y_n) → d_*`, `x_n → x`, `y_n → y`; then `x ≠ y`. Choose a polygonal path `γ_n` in `D` from `x_n` to `y_n` of length at most `d(x_n,y_n) + 1/n`, and use it as the drive. Then `X` runs along `γ_n` without touching the boundary and ends at `y_n`.

*Going round the tips.* `Y` might meet a tip `q`. If so, stop just before, insert a short path that takes `Y` inside the closure of `D` to a point `q'` near `q` with `<q'-q,v> > 0`, where `v` is the present velocity of the drive, and go on. Such a `q'` exists because `θ > π`. While the drive has velocity `v`, `<Y,v>` does not decrease, so `Y` does not meet `q` again on this segment of the drive. So there is at most one insertion for each segment and each tip, and all of them together are as short as we like. In particular `X` stays in `D`. A last tiny step moves `Y` off the boundary.

So `𝓡` contains a pair `(x_n',y_n')` with `x_n' = y_n + o(1)` and `d(x_n',y_n') ≤ length(Y) + o(1) ≤ length(γ_n) + o(1) ≤ d_* + o(1)`. As `d(x_n',y_n') ≥ d_*`, the difference of the two lengths tends to `0`, and by (3) so does the total push of `Y`. So `y_n' = y_n + (y_n - x_n) + o(1)`: the pair `(x_n,y_n) → (x,y)` has been replaced by one that tends to `(y, y + (y-x))` and is again minimal. After `k` rounds the first point tends to `x + k(y-x)`. For large `k` this is outside the bounded set `D`. So `d_* = 0`.

*From positive probability to probability one.* By what was shown, each pair `(x,y)` in `D × D` has a neighbourhood from which `|Z| < ε` is reached within a fixed time with probability at least some `p > 0`. Finitely many neighbourhoods cover the pairs at distance at least `κ` from the boundary. For small `κ`, `X_1` and `Y_1` are both at distance at least `κ` from the boundary with probability at least `1/2`, from every start, since the transition density at time `1` is bounded. So the event happens in each of infinitely many trials with conditional probability bounded below. ∎

## 2. One visit to a corner

Fix a corner `c_0 = 0`. Put `R = |X| + |Y|` and `w = |Z|/R ≤ 1`.

**Lemma 2.** There are `δ, r_1, r, C > 0` with the following property. Let `R ≤ r_1/2` and `0 < |Z| ≤ r` at the start. Then there is a stopping time `T` with `R ≥ r_1` or `|Z| ≥ r` at `T`, or `T = ∞`, such that `E sup_{t≤T}|Z_t|^δ ≤ C|Z_0|^δ`.

*Proof.* Let `V = |Z|^δ(1 + w^κ)`. We define steps `0 = σ_0 < σ_1 < ...`; `T` is the first `σ_i` at which `R ≥ r_1` or `|Z| ≥ r`. So a step always begins with `R < r_1` and `|Z| < r`. We show for every step that begins at `σ_i`, with a constant `c > 0`,

(4) `E[V_{σ_{i+1}}; σ_{i+1} < T | past] ≤ (1-c)V_{σ_i}`.

Constants are chosen in the order `r_1, M, κ, δ, r`, and the sides are as in Section 0 up to distance `10r_1` from the corner. `r_1` is the same for all corners and small against their distances from each other and from the joints; at the end take the smallest `δ` and `r`. Let `R_0, Z_0, w_0` be the values at the beginning of the step.

*The steps fill `[0,T]`.* They are described below. Suppose infinitely many end before a finite time. There `R` has a limit, not `0`, since corners are not hit. So `w = |Z|/R` has a limit too. A step that lasts `R_0^2` or changes `R` by the factor `e` can then occur only finitely often. Every other far step takes `w` from at most `1/M` to at least `c_1/e > 1/M`, and every other near step takes it back to `1/(eM)`. So these alternate and `w` has no limit, a contradiction. If the points meet, `V = 0` from then on.

*Far step: `w ≤ 1/M`.* The step ends after time `R_0^2`, or when `R` leaves `[R_0/e, eR_0]`, or when `|Z| = c_1R_0`, with `c_1` so small that (2) holds up to then. Let `a = log(|Z|/|Z_0|)` and `β = log(R/R_0)` at the end.

- `a ≤ Cr_1ℓ`, where `ℓ = (L^X+L^Y)/R_0` has exponential moments.
- `E max(a,-1) ≤ -2c_2` with `c_2 > 0`, if `r_1` is small and `M` large. Here `c_2` does not depend on `r_1`. Suppose not, for a fixed small `r_1` and a sequence with `|Z_0|/R_0 → 0`. Rescale by `1/R_0`. The domains converge in `C^2` away from the tip, to a rescaled copy of `D` or to the infinite sector with angle `θ`, and `X` starts at a distance near `1/2` from the corner. By Lemma 2 of the first page `limsup a ≤ Cr_1ℓ + Σ log|cos α|` over the excursions of the limit path from side to side. (The ends of the steps converge to the end for the limit path: `|X|` passes each level at once after hitting it, and `|Z| = c_1R_0` does not happen for large `j`.) With probability at least `p > 0`, not depending on the sequence, there is such an excursion before the step ends. As `θ` is not `0, π, 2π`, it contributes at most `-c`.
- `|E β| ≤ C(r_1 + 1/M)`. Indeed `β` differs from `log(|X|/|X_0|)` by at most `C(w + w_0)`, whose mean is at most `C/M`, and by (1) the mean of the logarithm is at most `C E L^X ≤ Cr_1`.

So, for `δ ≤ κ`, replacing `a` by `max(a,-1)` and expanding the exponential,

`E|Z|^δ ≤ (1 - δc_2)|Z_0|^δ` and `E(|Z|^δ w^κ) = |Z_0|^δ w_0^κ E exp((δ+κ)a - κβ) ≤ |Z_0|^δ w_0^κ (1 - 2(δ+κ)c_2 + κC(r_1+1/M) + Cκ^2) ≤ (1 - κc_2/2)|Z_0|^δ w_0^κ`,

if `r_1`, `1/M` and then `κ` are small.

*Near step: `w > 1/M`.* Then `R_0 < Mr`. The step ends when `w = 1/(eM)` or `R = r_1`. We claim that this happens after a number `N` of attempts with `P(N > k) ≤ (1-p)^k`. An attempt from a state with `|X| + |Y| = R` and `w ≥ 1/(eM)` has two parts. First wait for the time `t_0R^2`, `t_0` small. With probability at least `1/2` both points are then at distance at least `c(t_0)R` from the boundary and the pushes were at most `C√t_0 R`: the densities at that time are bounded, and the local times have mean at most `C√t_0 R`. Then let `B` follow the segment `KRb`, in time `R^2`, with an error below `c(t_0)R/2`. As `<b,n> ≥ c` on both sides, `D` is near the corner the region above a Lipschitz graph over the line orthogonal to `b`, also when `θ > π`. The shifts `x → x + sb`, `s > 0`, map this region into itself. So neither point touches the boundary as long as `R ≤ r_1`. At the end `|Z| ≤ 2R` and `|X| + |Y| ≥ KR`, so `w ≤ 2/K < 1/(eM)` for large `K`, unless `R` has reached `r_1` before; in both cases the step has ended. The second part has a probability that depends only on `K` and `t_0`.

In one attempt `|Z|` grows at most by a factor with bounded moments, as `|Z| ≥ R/(eM)`. With the geometric tail of `N` this gives `E sup(|Z|/|Z_0|)^δ → 1` as `δ → 0`, uniformly. If the step ends before `T`, then `w = 1/(eM)` at its end, so `w^κ ≤ w_0^κ - 2c_3` with `c_3 = M^{-κ}(1-e^{-κ})/2`. So the left side of (4) is at most `|Z_0|^δ(1 + w_0^κ - 2c_3)(1 + o(1))`, which is at most `(1-c)V_{σ_i}` for small `δ`.

*Summing up.* By (4), `E[V_{σ_i}; σ_i < T] ≤ (1-c)^iV_0`. In every step, also in the one that ends at `T`, `E sup|Z|^δ ≤ C|Z_{σ_i}|^δ`. So `E sup_{t≤T}|Z_t|^δ ≤ Σ_i C(1-c)^iV_0 ≤ C'|Z_0|^δ`. ∎

## 3. The end of the proof

**Lemma 3.** There are `δ_0, r > 0` such that for every `τ` there is `C_τ` with `E sup_{t≤τ∧ζ}|Z_t|^{δ_0} ≤ C_τ|Z_0|^{δ_0}` whenever `0 < |Z_0| ≤ r`, where `ζ` is the first time with `|Z| ≥ r`.

*Proof.* Divide the time into visits to corners, which begin when `R ≤ r_1/2` for a corner and end at the time `T` of Lemma 2, and the times between them. Between the visits (2) holds, as `r` is small compared with `r_1`, and the local time up to `τ` has exponential moments, so there and in a visit (Lemma 2) `E sup|Z|^δ` grows at most by a factor `C_1`, which may depend on `τ`; here `δ` is decreased if necessary (Jensen). In each round `X` moves by at least `r_1/8`, so the number `n` of rounds up to `τ` has `P(n ≥ k) ≤ C_λe^{-λk}` for every `λ`. Take `λ > log C_1`, `δ_0 = δ/2`, and use the Cauchy-Schwarz inequality on each event `{n = k}`. ∎

**Lemma 4.** Fix `τ`. For every `N` there are `δ' > 0` and `r' > 0` with `E|Z_τ|^{δ'} ≤ e^{-δ'N}|Z_0|^{δ'}` whenever `0 < |Z_0| ≤ r'`.

*Proof.* Let `A = log(|Z_τ|/|Z_0|)`. By Lemma 3, `P(ζ ≤ τ) ≤ C(|Z_0|/r)^{δ_0}`, and `|Z| ≤ diam D`; so for `δ' < δ_0` the event `ζ ≤ τ` adds at most `o(1)|Z_0|^{δ'}`, and `E e^{δ'A} ≤ C` for `δ' ≤ δ_0/2`. By expanding the exponential it is enough to show: for every `N` there are `m` and `r'` with `E max(A,-m) ≤ -N-1` for all starting points with `|Z_0| ≤ r'`.

(For the last step: `E e^{δ'A} ≤ 1 + δ'E max(A,-m) + C_mδ'^2`.)

*Starting points near a point `x` that is not a corner or a joint.* By Lemma 2 of the first page `limsup A ≤ -F` along every sequence with `x_j, y_j → x`, where `F` is the integral of the curvature against `dL^X` up to `τ` plus the sum of `|log|cos α||` over all excursions of `X`. The positive parts of `A` are uniformly integrable by Lemma 3. So `limsup E max(A,-m) ≤ -E_x min(F,m)`. Now `E_x F = +∞`: let `s = 2^{-k}` and consider one side at distance between `s` and `2s` from a corner. The transition density is bounded below for times in `[τ/2,τ]`, so the expected local time there is at least `cs`; the rate of excursions from there to the other side, at distances between `s` and `2s`, is at least `c/s`; each contributes at least `c`. So every `k` contributes at least `c`. Hence some `m` and a neighbourhood of `x` do what we want, for any given `N`.

*All starting points.* Apply this with `τ/2` instead of `τ` and compactness to the points at distance at least `κ` from all corners and joints: `E max(A,-m) ≤ -N'` there, with `N'` as large as we like. For small `κ`, `X_{τ/2}` has distance at least `κ` from all of them with probability at least `1/2`, from every starting point. Let `A_1` be the change of `log|Z|` in `[0,τ/2]` and `A_2` the one in `[τ/2,τ]`. By Lemma 3 the positive parts of both have mean at most `C`, where `C` does not depend on `N'`. As `max(A,-m) ≤ A_1^+ + max(A_2,-m)`, we get `E max(A,-m) ≤ 2C - N'/2`. (If `|Z_{τ/2}|` is not small, use again that this has probability at most `C|Z_0|^{δ_0}`.) ∎

**Proof of part (b).** Given `N`, take `δ', r'` from Lemma 4. Start with `|Z_0| ≤ r'/2`. The numbers `|Z_{jτ}|^{δ'}`, up to the first one above `r'^{δ'}`, form a supermartingale. So with probability at least `1 - 2^{-δ'}` none is above, and then by Borel-Cantelli `limsup_j (1/j) log|Z_{jτ}| ≤ -N`. Lemma 3 and Borel-Cantelli fill the gaps. By Lemma 1 and the strong Markov property, at arbitrarily late times the conditional probability of `limsup (1/t) log|Z_t| ≤ -N/τ` given the past is at least `1 - 2^{-δ'}`. By Lévy's zero-one law it has probability one. `N` was arbitrary. ∎

## 4. Joints and no corner

Now all angles are `π`, as in a stadium. So the boundary is `C^{1,1}`, and the curvature `ν` is bounded and continuous except for jumps at the joints. We go through the first page.

**The exponent is positive.** `q = n^2` is now a Lipschitz map. Theorem 3 there, with its equality case, holds for such `q`. Its proof uses the regularity of `q` only to say that for almost every `(t,θ)` the sets `A_i` are finite unions of arcs, of which neighbouring ones have neighbouring numbers. For a Lipschitz `q` almost every value is taken finitely often, and only at points where `q` has a derivative other than `0`; so `q` crosses it there, and the same is true. The boundary itself enters only through conformal invariance: `D` is the conformal image of a domain with analytic boundary, and by the theorem of Kellogg and Warschawski the map and its inverse are `C^1` up to the boundary, so `q` stays Lipschitz. As there are no corners, `∫ν dx = 2π(1-k)`. So 1.1 there gives `Λ(D) > 0`.

**The contraction.** (5) of the first page holds, as `<w-z,n(z)> ≥ -C|w-z|^2` on a `C^{1,1}` boundary. (4) holds for pairs at a fixed positive distance from the joints. So Lemma 2 there holds for every starting point `x` that is not a joint, since joints are not hit. Let `x` be a joint. After any time `h > 0` the path has a positive distance from all joints. So, given the past up to `h`, Lemma 2 holds on `[h,τ]`, and by (5) the time up to `h` contributes at most a factor `exp(2CL^X_h)` in the limit, which tends to `1` as `h → 0`. No excursion begins at time `0`, because `L^X` grows at once; so for small `h` all excursions that count lie in `[h,τ]`. So Lemma 2 holds for all `x`, and "From Lemma 2 to a contraction" there applies without change and gives (6).

**The end.** As there, with Lemma 1 above in place of Lemma 3.1 of BCJ. This proves part (a) for domains without corners. With a corner, (a) follows from (b). ∎
