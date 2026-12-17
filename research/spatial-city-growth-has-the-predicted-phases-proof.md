---
rg: 2
id: spatial-city-growth-has-the-predicted-phases-proof
kind: route
title: "Bound the expected density of foundings at each point by itself: weak influence lets nearby cities grow whatever their number; below the border the integral of log-influence is an energy"
target: spatial-city-growth-has-the-predicted-phases
requires: []
---

Notation as on the claim page. `γ = dα/β`, `q = β/d` (so `α = γq`), `|A|` is volume, `v` the volume of the unit ball, `D(y,r)` a closed ball intersected with `Q`. `F_t` is the history up to time `t`. `C, c > 0` depend only on `d, α, β, c0` and may change from line to line. "Dyadic" means a power of 2. Further:

* `m(t) = min_y I(y,t)`; `u(y,t) = 1/(1+I(y,t))`. Influence never decreases, so `u` is nonincreasing in `t`. Given `F_t`, the arrival `t+1` founds a city in `A` with probability `∫_A u(y,t) dy`.
* `Ψ(y,t) = Σ_(s=1)^(t-1) u(y,s)`, `Θ(t) = sup_y Ψ(y,t) ≤ t`. Monotonicity gives `(t-1) u(y,t) ≤ Ψ(y,t)`, so `(1.0)  1 + m(t) ≥ (t-1)/Θ(t)`.
* `a_i(t)` is the volume of the sphere of city `i`, `z_i = N_i/t`. So `Σ a_i = Σ z_i = 1`. City `i` gets the next arrival with probability `p_i = ∫_(sphere) I/(1+I)`, and `a_i (1 - 1/m) ≤ p_i ≤ a_i`.

## 0. Two tools

**Concentration (0.1).** Let `X_1, X_2, ...` be adapted with values in `[0,1]`, `S_n` their sum, `A_n` the sum of the conditional expectations given the past, `λ > 0`. Then `P(S_n ≥ 2A_n + λ for some n) ≤ e^(-λ)` and `P(S_n ≤ A_n/2 - λ for some n) ≤ e^(-λ)`.

*Proof.* `e^x ≤ 1 + (e-1)x` and `e^(-x) ≤ 1 - (1-1/e)x` on `[0,1]`. So `exp(S_n - (e-1)A_n)` and `exp(-S_n + (1-1/e)A_n)` are nonnegative supermartingales that start at 1. In the first event the first exponent is at least `(3-e)A_n + λ ≥ λ`, in the second event the second is at least `(1/2-1/e)A_n + λ ≥ λ`. Use the maximal inequality. QED

**Volume (0.2).** City `i` has influence at least `b` exactly on the ball about `x_i` of radius `ρ_i = (c0 N_i^α/b)^(1/β)`, its `b`-ball, of volume `v c0^(d/β) b^(-d/β) N_i^γ`. So `|{y : I(y,t) ≥ b}| ≤ C b^(-d/β) Σ_i N_i^γ`. Here `Σ N_i^γ ≤ t^γ M(t)^(1-γ)` if `γ < 1` (Hölder), and `Σ N_i^γ ≤ t^γ` if `γ ≥ 1`. Taking `b = m(t)`: `a_i ≤ C N_i^γ m(t)^(-d/β)`.

## 1. Lower bounds for the number of cities

Let `α ≤ 1` and `g(t) = 1 + Σ_(s<t) s^(-α)`, of order `t^(1-α)`, or `log t` if `α = 1`.

*Case `γ < 1`.* Let `k = 1 - α + q = 1/κ`, so `k - 1 = q - α > 0`. With `b = C t^α M^(q-α)` and `C` large, (0.2) shows `I ≤ b` on half of `Q`. So a city is founded in the next step with probability at least `c t^(-α) M(t)^(-(k-1))`. On `{M(t) ≤ n}` the sum of these probabilities up to time `t` is at least `c1 g(t) n^(-(k-1))`. Let `n^k = c1 g(t)/8`; then the sum is at least `8n`, and (0.1) with `λ = 2n` gives `P(M(t) ≤ n) ≤ e^(-2n)`. Summing over times with `g(t_j)` of order `2^j`: almost surely `M(t) ≥ c g(t)^κ` for large `t`. For `α < 1` this is `c t^θ`, for `α = 1` it is `c (log t)^(d/β)`.

*Case `γ ≥ 1`.* In the same way with `b = C t^α`: almost surely `M(t) ≥ c g(t)` for large `t`.

## 2. Weak influence cures itself

**Lemma 2.** Let `y ∈ Q`, `0 < r ≤ 1`, `K ≥ 1`, `T ≥ 1` integers, and `b ≥ 1` with

* `b ≤ c (T/K)^α r^(-(β-dα))` if `γ < 1`;  `b ≤ c (T/(K log 2T))^(β/d)` if `γ ≥ 1`.

Consider the event that at time `T` there is a city in `D(y,r/2)`, at time `2T` there are at most `K` cities in `D(y,3r)`, and `I(y',2T) < (8K)^(-β) b` for some `y' ∈ D(y,r/2)`. Its probability is at most `exp(-c T b^(-d/β))`.

*Proof.* Let `τ` be the first `t ≥ T` for which there are more than `K` cities in `D(y,3r)` or `inf_(y' ∈ D(y,r/2)) I(y',t) ≥ (8K)^(-β) b`. The event is contained in `{τ > 2T}`. Let `T ≤ t < τ` and choose `y' ∈ D(y,r/2)` with `I(y',t) < (8K)^(-β) b`. For each city `i`

`b (ρ_i/|y'-x_i|)^β = c0 N_i^α |y'-x_i|^(-β) ≤ I(y',t)`, so `ρ_i < |y'-x_i|/(8K)`.

There are at most `K` cities in `D(y',2r) ⊂ D(y,3r)`, and their `b`-balls have radius less than `r/(4K)`. Let `x_1 ∈ D(y,r/2) ⊂ D(y',r)`, and let `𝒞` be the set of cities in `D(y',2r)` whose `b`-balls can be reached from the `b`-ball of `x_1` through a chain of intersecting `b`-balls of cities in `D(y',2r)`. The union `W` of the `b`-balls of `𝒞` (within `Q`) lies in `D(y', r + K·r/(2K)) = D(y',3r/2)`. A city outside `D(y',2r)` has a `b`-ball all of whose points are farther than `(7/8)·2r` from `y'`, so it does not meet `W`. At a point `w ∈ W` the influence is at least `b`; the ruling city of `w` therefore has `w` in its `b`-ball, so it belongs to `𝒞`. Thus `W` is divided among the cities of `𝒞`, city `i` having the part `W_i`.

Let `h(n) = Σ_(l=1)^n l^(-γ)` and `G(t) = Σ h(N_i(t))`, summed over the cities in `D(y,3r)`. One arrival increases `G` by a number in `[0,1]`. An arrival in `W_i` joins city `i` with probability `I/(1+I) ≥ 1/2`. So the conditional expectation of the increase is at least

`(2.1)  (1/2) Σ_(i ∈ 𝒞) |W_i| (N_i+1)^(-γ) ≥ c b^(-d/β) Σ_(i ∈ 𝒞) |W_i|/|B_i| ≥ c b^(-d/β) |W| / max_(𝒞) |B_i| ≥ c b^(-d/β)`,

where `B_i` is the full `b`-ball in `R^d`, `|B_i| = v c0^(d/β) b^(-d/β) N_i^γ`. In the last step `W` contains the largest ball of `𝒞` intersected with `Q`, which has at least the part `2^(-d)` of its volume, since the centre is in `Q` and the radius is less than `1/2`. The number of cities does not occur in (2.1).

By (0.1) with `λ` a quarter of `a = c T b^(-d/β)`, we have `G(2T) ≥ a/4` on `{τ > 2T}`, outside an event of probability `e^(-a/4)`. But then the at most `K` cities in `D(y,3r)` have a largest one, of size `N`, with `h(N) ≥ a/(4K)`.

* `γ < 1`: `h(N) ≤ N^(1-γ)/(1-γ)`, so `N ≥ c (T b^(-d/β)/K)^(1/(1-γ))`. All points of `D(y,r/2)` are at most `4r` from this city, so they have influence at least `c (T/K)^(α/(1-γ)) b^(-γ/(1-γ)) r^(-β)`. This is at least `b` if `b^(1/(1-γ)) ≤ c (T/K)^(α/(1-γ)) r^(-β)`, that is, `b ≤ c (T/K)^α r^(-β(1-γ))`, our hypothesis. So `τ ≤ 2T`, a contradiction.
* `γ ≥ 1`: `h(N) ≤ 1 + log 2T` since `N ≤ 2T`. This contradicts `h(N) ≥ a/(4K) = c T b^(-d/β)/K` by hypothesis. QED

Let `b*(T)` be the largest `b` allowed. If the event of the lemma does not happen for `b = b*(T) ≥ 1`, there is a city in `D(y,r/2)` at time `T` and there are at most `K` in `D(y,3r)` at time `2T`, then `u(y',2T) ≤ (8K)^β/b*(T)` on `D(y,r/2)`. If `b*(T) < 1` this is trivial.

## 3. The expected density of foundings

**Lemma 3.** Let `s_1` be the first time with a city in `D(y,r/2)`. For `λ ≥ 1`, outside an event of probability `e^(-λ)`: `Ψ(y',t ∧ s_1) ≤ C λ r^(-d)` for all `t` and all `y' ∈ D(y,r/4)`.

*Proof.* Before `s_1` all cities are farther than `r/2` from `y`. For `x ∈ D(y,r/4)` then `|x-x_i| ≥ |y-x_i|/2`, so `u(x,s) ≥ 2^(-β) u(y,s)`, and also `|x-x_i| ≤ 2|y-x_i|`, so `u(x,s) ≤ 2^β u(y,s)`. The probability of a founding in `D(y,r/4)` in the next step is at least `c r^d u(y,s)`. No such founding happens before `s_1`, so by (0.1) `c r^d Ψ(y,s_1-1) ≤ 2λ`. QED

**Proposition 4.** Let `g(t) = 1 + Σ_(s<t) s^(-α)` if `γ < 1`, and `g(t) = 1 + Σ_(s<t) s^(-β/d) (log 2s)^(β/d)` if `γ ≥ 1`. Put `κ' = κ` if `γ < 1` and `κ' = 1` if `γ ≥ 1`. There is `C` such that for all `t`, `λ ≥ 1` and `P ≥ C (λ^C g(t))^(κ')`, `P ≥ Cλ`:

`P(P/2 < Θ(t) ≤ P) ≤ C P e^(-λ)`.

*Proof.* Let `K` be the least integer `≥ Aλ`, with a large constant `A`, and define `r ≤ 1` by `r^d = c2 K/P`, `c2` small. Take a net `Y` in `Q` such that the balls `D(y,r/4)`, `y ∈ Y`, cover `Q`; `|Y| ≤ C r^(-d) ≤ CP`. The following holds on `{Θ(t) ≤ P}` for all `y ∈ Y`, outside an event of probability at most `C P e^(-λ)`.

*(a)* The number of cities in `D(y,3r)` at time `t` is at most `K`. Indeed the founding probabilities add up to `∫_(D(y,3r)) Ψ(x,t) dx ≤ C r^d P ≤ K/4`; use (0.1) and count the first city.

*(b)* The conclusion of Lemma 3.

*(c)* The conclusion of Lemma 2 with `b = b*(T)` for all dyadic `T` with `2T ≤ t` and `T ≥ T_0`, where `T_0 = P/64` if `γ < 1` and `T_0 = 1` if `γ ≥ 1`. The sum of the probabilities of error is as small as claimed: for `γ < 1`

`T b*(T)^(-d/β) = c K^γ (T r^d)^(1-γ) ≥ c K (T/T_0)^(1-γ)`, because `T_0 r^d = cK`;

for `γ ≥ 1` it is at least `c K log 2T`. In both cases the sum over dyadic `T` is at most `C e^(-cK) ≤ C e^(-λ)`.

Now let `y' ∈ D(y,r/4)` and `s_1 = s_1(y)`. Let `T_1` be the least dyadic number with `T_1 ≥ max(s_1,T_0)`. Then

`Ψ(y',t) ≤ Σ_(s < 2T_1, s < t) u(y',s) + Σ_(T ≥ T_1 dyadic, 2T ≤ t) 2T u(y',2T)`.

Since `2T_1 ≤ 4 max(s_1,T_0)` and `u` is nonincreasing, the first sum is at most `4T_0 + 4Ψ(y',s_1 ∧ t) + 4 ≤ P/16 + 4 + Cλ r^(-d)`, and `λ r^(-d) ≤ P/(c2 A)`. By (a), (c) and the remark after Lemma 2 the second sum is at most `C K^C Σ_T T/b*(T)`. For `γ < 1` this is at most

`C K^C r^(β-dα) Σ_T T^(1-α) ≤ C K^C P^(-(q-α)) g(t)`,

and for `γ ≥ 1` it is at most `C K^C g(t)`. (The sum over dyadic `T ≤ t` of `T f(T)` is comparable with the sum of `f(s)` over `s ≤ t` for these functions.) If `A` is large, and `P` is as in the hypothesis with `C` large, all terms together are less than `P/4`; note `1 + q - α = 1/κ`. So `Θ(t) ≤ P/4`, which contradicts `Θ(t) > P/2`. QED

**Corollary 5.** Almost surely, for large `t`:

1. `0 < α < 1`, `β > dα`: `Θ(t) ≤ t^θ (log t)^C`.
2. `α = 1`, `β > d`: `Θ(t) ≤ (log t)^κ (log log t)^C`, and `E Θ(t) ≤ (log t)^C` for all `t ≥ 2`.
3. `β ≤ dα`, `β < d`: `Θ(t) ≤ t^(1-β/d) (log t)^C`. If `β = d ≤ dα`: `Θ(t) ≤ (log t)^C`.
4. `α > 1` and `β > d`: `Θ(∞) < ∞`.

*Proof.* Sum Proposition 4 over dyadic `P`. For 1 and 3 take `λ = C log t` and dyadic times. For 2 take `λ = 5 log P`; the hypothesis holds for all `P ≥ P*(t) = (log t)^κ (log log t)^C`, the sum over `P ≥ P*(t)` is at most `C P*(t)^(-4)`, and this is summable over the times `exp(2^j)`; `Θ` is monotone and `P*(t^2) ≤ C P*(t)`. The expectation is at most `P* + Σ_(P ≥ P*) P·C P^(-4)`. For 4 note that `g` is bounded: for `γ < 1` because `α > 1`, for `γ ≥ 1` because `β > d`. With `λ = 5 log P` the hypothesis holds for all large `P`, uniformly in `t`, so `P(Θ(∞) > P) ≤ C P^(-4)`. QED

The founding probabilities add up to `∫ Ψ(y,t) dy ≤ Θ(t)`. By (0.1), almost surely `M(t) ≤ 2Θ(t) + 2 log t + 2` for large `t`; if `Θ(t)` is only a power of `log t`, use the times `exp(2^j)` and `λ = 2 log log t`, which gives `M(t) ≤ C (Θ(t^2) + log log t)`. If `Θ(∞) < ∞`, then `M(∞) < ∞`.

## 4. Balanced growth: part 1

Let `α < 1`, `β > dα`. Section 1 and Corollary 5 give the bounds for `M`, and (1.0) gives `m(t) ≥ t^(1-θ) (log t)^(-C)`.

*Upper bound for `I`.* By (0.2) and the bound for `M`, `|{I ≥ b}| ≤ C b^(-d/β) t^(γ+θ(1-γ)) (log t)^C`. Since `(γ + θ(1-γ)) q = α + θ(q-α) = 1-θ`, this is at most `1/log t` for `b = t^(1-θ) (log t)^C`.

*Largest city.* By (0.2) `a_i ≤ C N_i^γ m^(-d/β)`. An arrival in city `i` increases `N_i^(1-γ)` by at most `min(1, N_i^(-γ))`. So the conditional expectation of the increase at time `s` is at most `C m(s)^(-d/β) ≤ C s^(-(1-θ)/q) (log s)^C`. We have `1-θ = qκ` and `κ < 1`, so the sum up to `t` is at most `C t^(1-κ) (log t)^C`. By (0.1) with `λ = 4 log t`, for all of the at most `t` cities and dyadic `t`, `N_i(t)^(1-γ) ≤ t^(1-κ) (log t)^C`. Finally `1-κ = κ(q-α) = (1-θ)(1-γ)`. (The bound for `m` holds only from a random time on. Stop the process when it fails after a fixed `T_0`, use `N_i(T_0) ≤ T_0`, and let `T_0 -> ∞`. We will do this without mention below.)

*Small cities.* Cities with fewer than `t^(1-θ) (log t)^(-C')` inhabitants have together at most `M(t)` times this, less than `t/log t`. The exponent `ζ_*[N]` of the notes is about the area of their spheres instead. By (0.2) the cities with `N_i ≤ t^ψ` have total area at most `C M(t) t^(γψ) m(t)^(-1/q) ≤ t^(γ(ψ-(1-θ))) (log t)^C`, because `θ - (1-θ)/q = -γ(1-θ)`. This tends to 0 for `ψ < 1-θ`. The notes define all six exponents by expectations of quantities between 0 and 1; almost sure convergence to 0 gives convergence of these, by dominated convergence.

*Nearest city.* The balls of radius `r` about the cities have volume at most `C M(t) r^d ≤ 1/log t` for `r = t^(-θ/d) (log t)^(-C)`. For the other direction use Lemma 3 with `λ = C log t` for a net: if there is no city within `r` of `y` at time `t`, then `(t-1) u(y,t) ≤ Ψ(y,t) ≤ C r^(-d) log t`. If moreover `I(y,t) ≤ t^(1-θ) (log t)^C`, then `r^d ≤ t^(-θ) (log t)^C`. This proves part 1.

*The border.* For `β = dα`, `α < 1`, section 1 (`γ = 1`), Corollary 5.3 and (1.0) give `M(t) = t^(1-α+o(1))` and `m(t) ≥ t^(α-o(1))`.

## 5. The energy

Let `V(t) = ∫ log I(y,t) dy` and `U(t) = V(t) - α log t`.

**(5.1)** `V(t) ≤ C + q log^+(Σ N_i^γ)`. By (0.2) `V(t) ≤ ∫_0^∞ |{log I ≥ x}| dx ≤ ∫_0^∞ min(1, C e^(-x/q) Σ N_i^γ) dx`. Hence `U ≤ C + (q-α) log M(t)` if `γ < 1`, and `U ≤ C` if `γ ≥ 1`. For `γ > 1` use `Σ N_i^γ ≤ t N_(1)^(γ-1)`: `log(t/N_(1)(t)) ≤ (C - U(t))/(α - q)`. (For `γ > 1` this is Lemma 8 of Aldous's notes; the lower bound for the growth of `V` below is the idea of Lemma 7 of the notes.)

**(5.2)** If the next arrival joins city `i`, then `log I` increases on its sphere by `α log(1+1/N_i)`, and it decreases nowhere. A founding only increases it. So

`E[V(t+1) - V(t) | F_t] ≥ α Σ p_i a_i log(1+1/N_i)`.

The increase is never larger than a constant: if the arrival joins, at most `α log 2`; if it founds a city, at most `∫ log^+(c0|x|^(-β)/m(t)) dx = C m(t)^(-d/β)`, and `m(t) ≥ m(1) ≥ c`.

**(5.3)** With `log(1+1/N) ≥ 1/N - 1/(2N^2)`, `log(1+1/t) ≤ 1/t` and `Σ a_i^2/z_i - 1 = Σ (a_i-z_i)^2/z_i =: χ^2(t)`,

`E[U(t+1) - U(t) | F_t] ≥ (α/t) χ^2(t) - e_t`,  `e_t = α Σ a_i^2/(2N_i^2) + (α/m) Σ a_i^2/N_i`.

**Lemma 6.** Suppose almost surely `m(t) ≥ t^(α-ε)` for large `t` and every `ε > 0`, and either `γ > 1`, or `α = 1` and `γ < 1`. Then `Σ e_t < ∞` almost surely. Stopped as in section 4, the sum has finite expectation.

*Proof.* `ε` stands for small positive numbers. `Θ(t) ≤ Σ 1/m(s) ≤ t^(μ+ε)` with `μ = max(1-α,0)`, up to a random constant, so `M(t) ≤ t^(μ+ε)`. By (0.2) `a_i/N_i ≤ C N_i^(γ-1) t^(-γ+ε)`. For the second term of `e_t`, `Σ a_i^2/N_i ≤ max a_i/N_i`. This is at most `t^(-1+ε)` if `γ > 1` and at most `t^(-γ+ε)` if `γ < 1`; after multiplication with `1/m ≤ t^(-α+ε)` it is summable. For the first term let `s` run through `[T,2T)` and take the cities with `N_i ∈ [n,2n)`, `n` dyadic. Each city receives at most `n` arrivals in this range of sizes, so the sum over `s` of their total area is at most `C min(T, n T^(μ+ε))`, up to a logarithm, by (0.1) (or in expectation). So these terms contribute at most `C min(T, n T^μ) n^(γ-2) T^(-γ+3ε)`. For `n = T^ν` the exponent is linear in `ν` on `[0,1-μ]` and on `[1-μ,1]`. At `ν = 0` it is `μ - γ`, at `ν = 1` it is `-1`, and at `ν = 1-μ` it is, for `α < 1`, `1 + α(γ-2) - γ = -α - (1-α)(γ-1) < 0` (for `α ≥ 1` we have `1-μ = 1`). All are negative up to `3ε`. Sum over `n` and `T`. QED

## 6. Unbalanced growth: part 3

Let `β < dα`, so `γ > 1` and `q < α`.

**Step 1: `m(t) ≥ t^(α-ε)`.** By Corollary 5.3 and 5.4 there is `c > 0` with `M(t) ≤ t^(1-c)` and `m(t) ≥ t^c`, for large `t`. Fix `n_0`, and let `σ_t` be the total area of the spheres of cities smaller than `n_0`. There are at most `n_0 M(T)` arrivals up to time `T` that join a city smaller than `n_0`. By (0.1) `Σ_(t<T) σ_t ≤ C n_0 T^(1-c)`, so `Σ σ_t/t < ∞`. By (5.2) and Cauchy's inequality the expected increase of `V` is at least

`α (1-1/m)(1 - 1/(2n_0)) Σ_(N_i ≥ n_0) a_i^2/N_i ≥ α (1-1/m)(1-1/(2n_0)) (1-σ_t)^2/t`.

So these expectations add up to at least `α (1-1/n_0) log t` for large `t`. The increments of `V` are nonnegative and bounded, therefore the ratio of `V(t)` and the sum of the conditional expectations tends to 1 (Lévy). As `n_0` is arbitrary, `V(t) ≥ (α-ε) log t` for large `t`. By (5.1) `N_(1)(t) ≥ t^(1-Cε)`. The influence of this city is everywhere at least `c N_(1)^α`.

**Step 2: a city of positive share.** By Step 1, Lemma 6 and (5.3), `U(t) + Σ_(s<t) e_s` is a submartingale with bounded increments, and it is bounded above if it is stopped before `Σ e_s` exceeds `n`. So it converges almost surely, and the sum of its conditional drifts is finite. Hence `U(t)` converges and

`(6.1)  Σ_t χ^2(t)/t < ∞`.

By (5.1) `N_(1)(t) ≥ c_ω t` for large `t`, with a random `c_ω > 0`. So `m(t) ≥ c_ω t^α`, and by (0.2) `a_i(t) ≤ C_ω z_i(t)^γ`.

**Step 3: almost all cities stay bounded.** (The idea is that of Lemma 4 of the notes.) Work on the event that `a_i ≤ C' z_i^γ` for all `t ≥ T_0`, `C'` fixed, and stop when it fails. A city founded at time `T ≥ T_0` that has size `l` at time `t` grows in the next step with probability at most `C' (l/t)^γ`. So it reaches size `j` with probability at most

`Π_(l<j) (C' l^γ) · (Σ_(t ≥ T) t^(-γ))^(j-1) ≤ C_j T^(-(γ-1)(j-1))`.

Choose `j` with `(γ-1)(j-1) ≥ 2`. The sum over `T` is finite. So all cities, except a finite random set `F_0`, never reach size `j`. Their total population is at most `j M(t)`. Since `u ≤ 1/m ≤ C_ω t^(-α)`, `M(t)` is at most `C_ω t^(1-α)` for `α < 1`, `C_ω log t` for `α = 1`, and bounded for `α > 1`. The lower bounds are in section 1. The total area of the spheres of these cities is at most `C_ω M(t) t^(-γ) ≤ t^(-c)`.

**Step 4: the cities in `F_0`.** For `i ∈ F_0`

`(6.2)  z_i(t+1) - z_i(t) = (a_i(t) - z_i(t) + O(1/m(t)) + ξ_i(t))/(t+1)`,

with bounded martingale differences `ξ_i`. The series `Σ ξ_i(t)/(t+1)` converges, and its tail from `t` on is at most `t^(-1/3)` for large `t`. Choose `η > 0` with `C_ω η^(γ-1) ≤ 1/4`. While `z_i ≤ η`, the drift is at most `-(3/4) z_i + t^(-c)`. So either `z_i ≥ η/2` for all large `t`, or `z_i ≤ η` for all large `t`; and in the second case `z_i(t) ≤ t^(-c)` for large `t`, by comparison with the linear equation. (Add the tail of the martingale to `z_i` first.) Let `F` be the set of the cities of the first kind; it is not empty. All other cities together have population `O(t^(1-c))`, and the total area of their spheres is at most `C_ω Σ z_i^γ ≤ t^(-c)`.

**Step 5: a gradient flow.** Let `Δ` be the open simplex of vectors `(z_i)_(i ∈ F)` with `z_i > 0`, `Σ z_i = 1`. For `z ∈ Δ` let `S_i(z)` be the spheres when only the cities of `F` exist, with populations proportional to `z`, and

`Φ(z) = (1/α) ∫ log max_(i ∈ F) (z_i^α |y-x_i|^(-β)) dy`.

*(i)* The volumes `|S_i(z)|` are Lipschitz on compact subsets of `Δ`. The border of the spheres of `i` and `j` is a level set of `log|y-x_i| - log|y-x_j|`, a sphere or hyperplane, and this function has a gradient of length `|x_i-x_j|/(|y-x_i||y-x_j|) ≥ |x_i-x_j|/d`. Use the coarea formula.

*(ii)* `Φ` is `C^1` with `∂Φ/∂z_i = |S_i(z)|/z_i`. Therefore the field `X_i(z) = |S_i(z)| - z_i` is the gradient of `Φ` for the metric `Σ dz_i^2/z_i` on `Δ`, and `dΦ(X) = Σ X_i^2/z_i ≥ |X|^2`.

*(iii)* `Φ` is definable in the o-minimal structure `R_(an,exp)`. In the variables `w_i = z_i^(α/β)` it is `(β/α) ∫_Q log max_i (w_i/|y-x_i|) dy`, the integral of the logarithm of a semialgebraic function. Theorem 1.3 of R. Cluckers, D. J. Miller (*Stability under integration of sums of products of real globally subanalytic functions and their logarithms*, Duke Math. J. 156, 2011; for volumes already G. Comte, J.-M. Lion, J.-P. Rolin 2000) applies to the function `1_Q(y) log max_i (w_i/|y-x_i|)` on `(0,∞)^F × R^d`, which is integrable in `y` for each `w`. So the integral is a sum of products of globally subanalytic functions of `w` and their logarithms. The map `z -> w` is definable in `R_(an,exp)`, which is o-minimal (L. van den Dries, C. Miller, Israel J. Math. 85, 1994).

If `F` has one element there is nothing to prove. Otherwise use `|F|-1` of the `z_i` as coordinates on `Δ`. Given a number `Φ_∞`, let `U = {z ∈ Δ : Φ(z) < Φ_∞}`, a bounded open set, and `f = Φ_∞ - Φ > 0` on `U`. Theorem 1 of K. Kurdyka (*On gradients of functions definable in o-minimal structures*, Ann. Inst. Fourier 48, 1998) gives `ρ, c > 0` and a definable, strictly increasing `C^1` function `ψ` on `(0,ρ)` with `|∇(ψ∘f)| ≥ c` where `0 < f < ρ`; subtract a constant so that `ψ(0+) = 0`. On a compact `L ⊂ Δ` we have `|∇f| ≤ C|X|` by (ii). So `ψ'(Φ_∞ - Φ(z)) |X(z)| ≥ c` for `z ∈ L`, `0 < Φ_∞ - Φ(z) < ρ`, with another `c`.

Let `s = log t`. By Step 4 and (6.2) we can change the shares of the cities in `F` by at most `e^(-cs)` (normalize, interpolate, add the tail of the martingale) and get a curve `w(s)` in a compact subset of `Δ` with `w' = X(w) + O(e^(-cs))`.

**Lemma 7.** Such a curve has finite length.

*Proof.* By (ii) `(d/ds) Φ(w) ≥ |X(w)|^2/2 - C e^(-2cs)`. So with `B` large, `Φ(w(s)) - B e^(-2cs)` is nondecreasing, up to renaming constants with derivative at least `|X|^2/2`, and it converges to a number `Φ_∞`. Let `x(s) = Φ_∞ - Φ(w(s))` and `v(s) = x(s) + B e^(-2cs)`. Then `v ≥ 0`, `v -> 0`, `v' ≤ -|X|^2/2`.

*Times with `x(s) ≥ B e^(-2cs)`.* Here `x ≤ v ≤ 2x`. The function `ψ'` is definable, so monotone near 0. If it is bounded, we may replace `ψ` by a linear function. If not, it is decreasing, and `ψ'(x) ≤ C/x` because `x ψ'(x) ≤ ψ(x)`. Then `log ψ'(x)/log(1/x)` has a limit in `[0,1]`, which is also the limit of `-x ψ''(x)/ψ'(x)` (germs of definable functions form a Hardy field). So `ψ'(2x) ≥ c ψ'(x)`, and `-(d/ds) ψ(v) ≥ ψ'(v)|X|^2/2 ≥ c ψ'(x)|X|^2 ≥ c|X|`. As `ψ(v)` is nonincreasing, the integral of `|X|` over these times is finite.

*The other times.* Let `s'` be the first such time in `[k,k+1]`. Then `∫_(s')^(k+1) |X|^2 ds ≤ 2v(s') ≤ 4B e^(-2ck)`. By Cauchy's inequality these times contribute at most `C e^(-ck)` in `[k,k+1]`. QED

So `z_i(t)` converges to some `X_i ≥ η/2` for `i ∈ F`, and to 0 for all other cities, and `Σ_F X_i = 1`. By (6.1) and continuity `X_i = |S_i(X)|`. This proves part 3.

## 7. Strong attraction: part 4

For `d = 2` this was proved before by A. Ferudun (October 2026, see the claim page), in a shorter way: a packing bound gives `M(t) = O(t^(2/(β+2)))`, and `N_(1) ≥ t/M` improves the exponent step by step. Here it follows from the sections above.

Let `α > 1`. If `β > d`, Corollary 5.4 gives `Θ(∞) < ∞`. If `β ≤ d`, then `β < dα` and by section 6 `m(t) ≥ c_ω t^α`, so again `Θ(∞) ≤ Σ 1/m(t) + C_ω < ∞`. The founding probabilities have a finite sum, so `M(∞) < ∞` almost surely. This proves part 4.

## 8. The critical line: part 2

Let `α = 1`, `β > d`. So `q > 1`, `γ = κ = 1/q < 1`. Section 1 and Corollary 5.2 give the bounds for `M`, since `M(t) ≤ C(Θ(t^2) + log log t)`. Let `J = I/t`. By (1.0) `m(t) ≥ t^(1-ε)`, so Lemma 6 applies.

Fix a large dyadic `L`, let `T = e^L`, `ℓ = log L`, and give the time `s ∈ {1,...,T}` the weight `1/s`. The total weight is `L + O(1)`. "Weight" always refers to this. All statements hold almost surely for large `L`; exceptional probabilities are at most `C/ℓ^2` and `ℓ` runs through multiples of `log 2`.

**(8.1) Equilibrium.** By (5.1) `E U(T) ≤ C + (q-1) E log M(T) ≤ Cℓ`, by Corollary 5.2. With (5.3) and Lemma 6 (stopped) `E Σ_(s<T) χ^2(s)/s ≤ Cℓ`, so the sum is at most `ℓ^3`. Let `δ = (1-κ)/2`. A time is *good* if `χ^2(s) ≤ L^(-1+δ)`. The times that are not good have weight at most `L^(1-δ) ℓ^3`. At a good time `|a_i - z_i| ≤ (z_i L^(-1+δ))^(1/2)`, so `a_i ≥ z_i/2` for every city with `z_i ≥ L^(-κ)`.

**(8.2) Low influence is rare.** `u(x,s) = 1/(1+sJ) ≥ (1/s)/(1+J)`. So for each `x` the times with `J(x,s) ≤ j` have weight at most `(1+j) Ψ(x,T)`, where `Ψ(x,T) ≤ L^κ ℓ^C`.

**(8.3) The outer part of a sphere.** Let `F_i` be the set of the points of the sphere of `i` farther than `c a_i^(1/d)` from `x_i`; `|F_i| ≥ a_i/2` for small `c`. There `J ≤ C z_i a_i^(-q)`. If `a_i ≥ z_i/2`, this is at most `C z_i^(1-q)`.

*Typical cities.* Let `ζ = L^(-κ+ε)`. At a good time the cities with `z_i ≥ ζ` have a total share of at most `2 Σ a_i ≤ 4|E_s|`, where `E_s = {x : J(x,s) ≤ Cζ^(1-q)}` and `ζ^(1-q) = L^(1-κ-ε(q-1))`, because `κq = 1`. By (8.2) `Σ_s |E_s|/s ≤ L^(1-ε(q-1)) ℓ^C`. So this share is at most `L^(-c)` outside a set of times of weight at most `L^(1-c)`. The cities with `z_i ≤ L^(-κ-ε)` have together at most the share `M(t) L^(-κ-ε) ≤ L^(-ε/2)`. We use this for the times in `[exp(L/2), exp(L)]`, where `log t` and `L` differ by a factor of at most 2; so `L` may be replaced by `log t`. This is the third statement of part 2.

*Holes.* Let `R^d = L^(-κ+ε)`, and let `H(t)` be the set of the points with no city within `R` at time `t`; it decreases in `t`. Let `t' = exp(L/3)`. By Lemma 3 with `λ = Cℓ` for a net of `L^C` points, `Ψ(y,t') ≤ C ℓ L^(κ-ε)` for all `y ∈ H(t')`. So for these `y` the times `s ≤ t'` with `J(y,s) ≤ j_1 = L^(1-κ+ε/2)` have weight at most `L^(1-ε/4)`. At the other times the city `i` that rules `y` is farther than `R` from `y`, so `c0 z_i ≥ j_1 R^β = L^(-κ+ε(q+1/2))` and `z_i ≥ ζ' = L^(-κ+εq)`. Hence

`|H(t')| (L/3 - 2L^(1-ε/4)) ≤ Σ_(s ≤ t') (1/s) Σ_(i: z_i ≥ ζ') a_i(s) ≤ L^(1-δ) ℓ^3 + Σ_(s ≤ t') (2/s) |{x : J(x,s) ≤ C ζ'^(1-q)}| ≤ L^(1-c)`,

by (8.1), (8.3) and (8.2). So `|H(t)| ≤ L^(-c)` for all `t ≥ exp(L/3)`.

*The largest city.* Let `t ∈ [exp(L/2), exp(L)]` and suppose `N_i(t) = ηt` with `η ≥ L^(-c')`. In `(ηt/2, t]` city `i` receives at least `ηt/2` arrivals, so by (0.1), used for all of the at most `t` cities and all integer starting times, with `λ = C log t`, there is `s` in this interval with `a_i(s) ≥ η/8`. Note `s/8 ≥ exp(L/3)`. On `F_i` at this time, `|F_i| ≥ η/16` and `J ≤ C η^(-q-1) ≤ L^(Cc')`. Take `x ∈ F_i`. If `x` is not in `H(s/8)`, there is a city within `R` of `x` at some dyadic time `T'` with `s/8 ≤ T' ≤ s/2`. By Corollary 5.2 and (0.1) no ball of radius `CR` contains more than `K = L^ε ℓ^C` cities up to time `T`. So Lemma 2 (for a net, radius `4R`; the error is `exp(-c T'^(1-γ))` up to powers of `L`) gives `J(x,s) ≥ c K^(-C) R^(-(β-d)) ≥ L^(1-κ-Cε)`. For small `ε` and `c'` this is a contradiction. So `F_i ⊂ H(s/8)` and `η/16 ≤ L^(-c)`, again a contradiction if `c'` is small. Therefore `N_(1)(t) ≤ t (log t)^(-c')` for large `t`. This proves part 2.

## 9. Two cities for ever: parts 5 and 6

The example of two cities on a line through the centre, the slope at the symmetric point, and coexistence for the equation and for the random process are due to A. Ferudun (October 2026, see the claim page), whose text has explicit constants. We found them independently and give our proof, because it is short with the lemmas above.

Let `d = 2`, `x_1 = (1/2 - D/2, 1/2)`, `x_2 = (1/2 + D/2, 1/2)`, `0 < D ≤ 1`, and let `f(z)` be the volume of the sphere of city 1 if the populations are proportional to `(z,1-z)`. By symmetry `f(1/2) = 1/2`. The sphere of 1 is `{log|y-x_1| - log|y-x_2| ≤ (α/β) log(z/(1-z))}`. On the line `y = (1/2, 1/2+h)` the left side has horizontal derivative `D/(D^2/4+h^2)`. So

`f'(1/2) = 4 (α/β) ∫_(-1/2)^(1/2) (D^2/4+h^2)/D dh = (α/β)(D + 1/(3D))`.

**The equation with two cities.** `dz/dt = φ(z) = f(z) - z`.

*Coexistence.* For `D = 1/√3` we get `f'(1/2) = (2/√3)(α/β) < 1` if `β > (2/√3)α`. Then `φ` changes its sign from + to - at `1/2`. By continuity this stays true for all positions in a neighbourhood: for small `ε_1` there `φ > 0` on `[1/2-ε_1, 1/2-ε_1/2]` and `φ < 0` on `[1/2+ε_1/2, 1/2+ε_1]`. Solutions that start in between stay there. For `β < 2α` this answers Conjecture 32(a) in the negative.

*Dependence on the start.* Let `β > 2α`, and choose `D` so small that `(α/β)/(3D) > 1`. Then `f'(1/2) > 1`, so `φ < 0` just below `1/2` and `φ > 0` just above. Solutions that start on different sides of `1/2` have limits on different sides, bounded away from `1/2`. This also stays true for positions in a neighbourhood. This answers in the negative the part of Conjecture 32(b) on the starting values. (Both limits are positive: for small `z` we have `f(z) ≥ c z^γ > z`.)

*Convergence for `n` cities and `β ≠ dα`.* If `γ > 1`, note that the largest share is always at least `1/n`. So `|S_i| ≤ C z_i^γ` with `C` depending on `n`; shares below a certain `η` decrease exponentially, and Step 5 applies to the others. If `γ < 1`, then `|S_i| ≥ c min(1, z_i^γ)` for fixed positions, all shares stay bounded below (this is A. Kriebel's theorem of October 2026, with explicit constants; see the claim page), and Step 5 applies to all. This proves part 6.

**The random process.** Let `2α > β > (2/√3)α` and let `ε_1` be as small as above and at most `0.005`. Let `O_1, O_2` be small neighbourhoods of the two points for `D = 1/√3`. For each `t_0`, with positive probability the first arrival is in `O_1`, the second founds a city in `O_2`, and up to time `t_0` the others join these two in turn. (Close to a city the influence is large.) So `z_1(t_0)` is as close to `1/2` as we like if `t_0` is large, in particular in the inner interval `[1/2-ε_1/2, 1/2+ε_1/2]`. Let `τ` be the first time after `t_0` when `z_1 ∉ [1/2-ε_1, 1/2+ε_1]`, or a later city reaches size `j`, or there are more than `t^(1-c)` later cities. Before `τ` we have `N_(1)(t) ≥ t/3`, so `m(t) ≥ c t^α` and `a_i ≤ C z_i^γ` with constants that do not depend on `t_0`. By Step 3 of section 6 the probability that a later city reaches size `j` before `τ` is at most `C/t_0`. The probability that there are ever too many later cities is small by (0.1), since they are founded with probability at most `C t^(-α)`. The later cities have a total share `O(t^(-c))` and a total area `O(t^(-c))`. So (6.2) reads

`z_1(t+1) - z_1(t) = (φ(z_1(t)) + O(t^(-c)) + ξ(t))/(t+1)`,

and `sup_(t ≥ t_0) |Σ_(t_0 ≤ s < t) ξ(s)/(s+1)| ≤ t_0^(-1/3)` outside an event of probability `C t_0^(-1/3)`. To leave `[1/2-ε_1, 1/2+ε_1]` the share `z_1` would have to cross one of the two outer intervals against the drift, which the noise cannot do. So for large `t_0` the probability of `τ = ∞` is at least `1/2`, given the start. On this event both shares stay in `[1/2-2ε_1, 1/2+2ε_1]`. This proves part 5. For `α > 1` the population outside the largest city is then unbounded, which answers Conjecture 1(c) in the negative for these exponents. QED
