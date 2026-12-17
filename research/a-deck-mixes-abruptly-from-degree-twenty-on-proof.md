---
rg: 2
id: a-deck-mixes-abruptly-from-degree-twenty-on-proof
kind: route
title: "The first blocker that comes to one of the two ends of a link tells from which side it came, and this alone speeds up the entropy enough; seven blocks of degrees finish the proof"
target: a-full-deck-mixes-abruptly-from-degree-twenty-on
requires: [a-full-deck-mixes-abruptly-from-degree-sixty-five-on, a-full-deck-mixes-abruptly-from-degree-five-hundred-on, a-deck-with-blanks-on-random-regular-graphs-has-cutoff, a-short-window-bounds-how-fast-a-blocked-card-spreads, centred-stars-bound-the-energy-of-a-full-deck, k-cards-cost-a-twentieth-of-k-free-cards-on-every-network]
---

**Setting.** For `d >= 65` see `a-full-deck-mixes-abruptly-from-degree-sixty-five-on`. Let `20 <= d <= 64`, `D = d-1`, `λ_2 = 1 - 2 sqrt(D)/d`, `V = 2λ_2`, and

    r = 1/d,     ρ = D/d = 1-r,     σ = d/D²,     h_1 = ((d-2)/d) log D.

A share `u` of the places is free, and `q = 1-u`. Only `0 <= u <= 0.4` is needed, so `q > 1/D`. All but `o(N)` places have a tree around them, up to any fixed distance; for graphs with this condition on the eigenvalues it is shown in the proof of `a-deck-with-blanks-on-random-regular-graphs-has-cutoff`, paragraph "Ramanujan graphs", with a theorem of Abért, Glasner and Virág. We quote:

* **[F]**, `a-deck-mixes-abruptly-from-degree-five-hundred-on-proof`, sections 1 to 3, 5 and 6. They hold for every `d >= 3`; the condition on negative eigenvalues there is needed for its section 4 only.
* **[W]**, `a-short-window-bounds-how-fast-a-blocked-card-spreads`: `h(u)` does not fall when `u` grows, and its inequality (b).
* **[C]**, `centred-stars-bound-the-energy-of-a-full-deck`, for two distances. It needs the trees up to distance 4.
* **[T]**, `k-cards-cost-a-twentieth-of-k-free-cards-on-every-network`: `L >= kλ_2/20` on layer `k`.

## 1. The first visible ring

Take the tree with a fixed end, `p`, its child `c`, and `𝓗(x) = D^{height of x}` as in [W], with `p` at height 0. `X_p, X_c` are the places of the two contents that start at `p` and `c`; both are free. The link `pc` aside, `p` and `c` have `2D` neighbours, the *tops*. Behind each top there is a *branch*. A ring between a top and `p` or `c` is *visible* if the top holds a blocker. Let `S` be the time of the first visible ring. It is *up* if the blocker comes from the parent of `p`, *side* if it comes from another child of `p`, and *down* if it comes from a child of `c`.

Two facts are used all the time.

* **(i)** The rings alone decide the paths of all contents. Given all rings, the other contents are blockers with chance `q`, independently.
* **(ii)** Before `S` the places `p` and `c` hold free contents. A ring between them and a free top does not change which places of the branch are blocked. So let each branch run by itself, without the link to the pair. Then the branches are independent, stationary and reversible, and `S` is the first ring of a top that is blocked at that time.

In (b) of [W] we look at a window of length `τ` and choose, with `t = S+σ` and `m = 1.4`,

    l = log D + δ,      δ = log(1/t)  if S < 1-σ and the ring is up or down;      δ = -m  if it is side;      δ = 0  otherwise.

For `x_k(s) ds = E[𝓗(X_p) just after S; S in ds, kind k]`, and `y_k` in the same way with `X_c`, this gives

    h(u) >= (uD/d) ( (1-1/D) log D + g ),
    g  =  sum over k of the integral of  (δ+(1-e^{-δ})/D) x_k - (δ+D(e^δ-1)) y_k.                               (1)

*Proof.* From every arrangement a card is a simple random walk, and `𝓗` is harmonic for it. So the mean of `𝓗(X_p)`, given everything up to `S`, does not change after `S`. The means of `𝓗(X_p)` and `𝓗(X_c)` are 1 and `1/D`. Put `l` into (b). For `δ = 0` everywhere this is the bound `u h_1`. Everything holds for each `τ`, and at the end `τ -> infinity`; the integrals in (1) then go from 0 to infinity. ∎

## 2. Four estimates

**Lemma 1.** For `0 <= u <= 0.4`

    (a)   x_up(s)    >=  qρ e^{-(1+qρ)s}
    (b)   x_down(s)  >=  qρ e^{-(1+qρ+ur-uρ)s}
    (c)   y_up(s) + y_down(s)  <=  qρ [ 2r(s+σ)E(s) + (ur/ρ)(s/D+s²/2) + ur²(s²/2+s³/6) ],     E(s) = e^{-(1+q)ρs + qρrs²/2}
    (d)   D · integral of y_side  >=  q(1-2r)/(1+qρ+ur),        and the integrals of all x_k have a sum of at most 1.

*Proof.* By Jensen's inequality a top has no visible ring during a set of times of length `a` with chance at least `e^{-rqa}`. If it is known to be blocked at one of the times, the chance is at least `e^{-ra}`.

*(a)* Count only the case that no link at `p` rings before `s` (chance `e^{-s}`), the parent is blocked at time `s` (chance `q`), and the `D` tops at `c` have no visible ring (chance at least `e^{-qρs}`). Then the parent rings at rate `r`, and `X_p` goes to height 1, where `𝓗 = D`. And `rD = ρ`.

*(b)* The ring comes from one of the `D` tops at `c`. For one of them to be blocked at time `s`, and none to have had a visible ring, the chance is at least `q e^{-rs - (D-1)rqs} = q e^{-(qρ+ur)s}`. The ring does not move `X_p`, if `X_p` is not at `c`. So `x_down >= qρ e^{-(qρ+ur)s} M(s)`, where `M(s)` is the mean of `𝓗(X_p(s))` on the event that `p` has had no visible ring and `X_p` never was at `c`. We show

    M(s)  >=  e^{-s} + integral over [0,s] of uρ e^{-t} e^{-qρ(s-t)} dt.

The first term is for "no ring at `p`". For the second, let `t` be the time of the first ring at `p`, let it be with the parent, and let the parent hold a free content. This has the density `ru e^{-t}`, and now `𝓗(X_p) = D`. From then on count only the case that `X_p` does not come back to `p`. Look at the branch of the parent alone, with `X_p` in it. Let `T_X` be the time during which `X_p` is at the parent, and `T_B` the time during which a blocker is there. While `X_p` is at the parent, the only link missing for the mean of `𝓗` to stay constant is the one to `p`. So the mean of `w = 𝓗(X_p) e^{-r(1-1/D)T_X}/D` stays 1. Given the branch, the link to `p` neither takes `X_p` back nor brings a blocker with chance `e^{-r(T_X+T_B)}`. So we need the mean of `D w e^{-(r/D)T_X - rT_B}`. Take `w` as a density. It depends on the rings only, so by (i) a blocker is at the parent with chance at most `q` at times when `X_p` is not there. As `1/D <= q`, Jensen's inequality gives at least `D e^{-rq(s-t)}`. The other `D-1` tops at `p` give `e^{-rq(D-1)(s-t)}`. This is the claim on `M`. The integral is `η(e^{-qρs}-e^{-s})` with `η = uρ/(1-qρ) < 1`, because `1-qρ = r+uρ`. So `M(s)` is at least a mean of two exponentials, and by convexity `M(s) >= e^{-(1-uρ)s}`.

*(c) The card from `c` has not left the pair before `s`.* Then no link from its place to a top has rung: factor `e^{-ρs}`. Let it be at `c` during a time `T_1` and at `p` during `T_2`. The tops at the other place had no visible ring. A top that is exposed during a time `a` avoids this with chance at most `1-q(1-e^{-ra})`: the exponential is convex, so `e^{-r·(time blocked)}` is at most the mean over the exposed times of `e^{-ra·1[blocked]}`. If the top is also to be blocked at time `s`, the chance is at most `q` times the same number, because by reversibility "blocked now" and "blocked then" are not negatively correlated. Since `1-e^{-x} >= x-x²/2`, all this together is at most `e^{-qρs+qρr(T_1²+T_2²)/2}`, so with `e^{-ρs}` at most `E(s)`. At time `s` the card is at `p` with chance at most `rs`. An up ring at rate `rq` leaves it with `𝓗 = D` if it was at `p`, and with `1/D` if at `c`. A down ring, at rate `rDq = qρ`, leaves it with 1 or `1/D²`. In all `2qρE(s)(rs+1/D²) = 2qρ r(s+σ)E(s)`.

*It has left the pair before `s`.* Let `ℓ` be the link by which it leaves for the first time. The first ring of `ℓ`, then or before, brought a content of the branch behind `ℓ` to the pair. This content is neither `X_p` nor `X_c`, also if the card meets `X_p` when it leaves; and it was free, because no ring before `S` is visible. Now we drop all conditions on visible rings but two: this content is free, and the top that rings at time `s` holds a blocker. Given the rings, both contents are fixed. If they are the same, or if the second one is `X_p` or `X_c`, the chance is 0. Otherwise it is `uq` by (i). So it is at most `uq`. From `c` the card leaves with the mean rate `ρ/D² = r/D` for the values of `𝓗`, from `p` with `rD + (D-1)r/D <= 1`, and it is at `p` with chance at most `rt`. After that the mean of `𝓗` stays constant. So the mean of `𝓗(X_c(s))` on this event is at most `r(s/D+s²/2)`. An up ring makes `𝓗` larger, namely `D` instead of 1, if the card is back at `p`. The chance for this is at most `r²(s²/2+s³/6)`: the card last came to `p` either from another neighbour of `p`, after a jump away from `p` (at most `ρrt²/2` jumps by time `t` in the mean), or from `c`, where it is with chance at most `rt` after it had left. With the rates `rq` for up and `qρ` for down, and `1+1/D = 1/ρ`, this is the rest of (c).

*(d)* Count only the case that no link at `c` rings before `s`. Then `D𝓗(X_c) = 1`. A side ring comes from one of `D-1` tops of `p`, and as in (b) the chance is at least `(D-1)rq e^{-s-(qρ+ur)s}` per time. Integrate; `(D-1)r = 1-2r`. The last statement holds because the mean of `𝓗(X_p)` is 1. ∎

## 3. A linear bound

Let `ℓ = σ(1+log(1/σ))` and

    α = 0.748 - 2ℓ + 2.7σ - 2.8σℓ - σ² - 0.49r,          β = 0.148 - 0.7σ,
    c_1 = 0.7534 + 1.4/D,      c_2 = 1.4 + 3.056/D,
    G_0 = ρα + c_1(1-2r)/2 - c_2 r,        G_1 = ρ(α-0.6β) + 0.3125 ( c_1(1-2r) + c_2 ).

**Lemma 2.** `g >= G_0 - G_1 u` for `20 <= d <= 64` and `0 <= u <= 0.4`.

*Proof.* We use the numbers

    I(k) = integral over [0,1] of log(1/s) e^{-ks} ds,        J = -I',        K(k) = integral over [0,1] of (1-s) e^{-ks} ds.

*Up and down, the gain.* In (a) `1+qρ <= 2-u`. In (b) `1+qρ+ur-uρ = 2-2u-r(1-3u) <= 2-2u+r/5`. In (1) leave out `(1-e^{-δ})/D >= 0`. For `k >= 0`

    integral over [0,1-σ] of log(1/(s+σ)) e^{-ks} ds  =  e^{kσ} · integral over [σ,1] of log(1/t) e^{-kt} dt  >=  (1+kσ)(I(k)-ℓ).

`I` is convex. The tangents at `u = 0.18` give `I(2-u)+I(2-2u) >= 1.38396 + 0.37932(u-0.18)`. Further `I(k) >= I(2) = 0.6596` for both exponents, and their sum is at least `2.8`; only for `u < r/10` the second exponent is above 2, by at most `r/5`, but then the sum is above `3.9`, and this is worth more. The term `r/5` costs at most `(r/5)J(1.2) = 0.0305r`. So this part is at least `qρ` times

    1.31568 + 0.37932u - 2ℓ + 2.8σ(0.6596-ℓ) - 0.0305r.

*Up and down, the loss.* As `log(1/t) <= (1-t)/t`, we have `δ+D(e^δ-1) <= d(1-t)/t`. In (c) `s <= t`. So the loss is at most `qρ` times

    integral over [0,1-σ] of (1-σ-s) [ 2E(s) + (u/ρ)(1/D+s/2) + ur(s/2+s²/6) ] ds.

The terms with `u` give at most `u(σ/2 + 1/(12ρ) + r/9)`, because `1/(Dρ) = σ`. The exponent of `E` is at most `-(2-u)s+2.5rs`, and `e^{2.5rs} <= 1+2.5rs e^{1/8}`. So the term with `E` is at most `2K(2-u) - 2σ·0.4323 + σ² + 0.4521r`. Here `0.4323` is a lower bound for the integral of `e^{-2s}` over `[0,1]`, and the last number is `5e^{1/8}` times the integral of `(1-s)s e^{-1.6s}`. `K` is convex, so `K(2-u) <= 0.28384 + 0.07352u` on `[0,0.4]`.

Gain minus loss is at least `qρ(α+βu)`. As `β > 0`, `(1-u)(α+βu)` is concave, and on `[0,0.4]` it lies above its chord `α-(α-0.6β)u`.

*Side.* Let `X` be the integral of `x_side` and `Y` that of `D y_side`. By (1) side rings give `-(m+(e^m-1)/D)X + (1-e^{-m}+m/D)Y >= -c_2X + c_1Y`. By (a), (b), (d)

    X  <=  1 - qρ/(1+qρ) - qρ/(1+qρ+ur-uρ)  <=  u/(2(2-u)) + 0.91r  <=  0.3125u + r.

To see the second step: `1/(1+qρ) = 1/(2-u-qr) <= 1/(2-u) + 0.32r`, and `1/2 - q(1-r)/(2q-r(1-3u)) = r(1+u)/(2(2q-r(1-3u))) <= 0.584r`. And by (d), since `1+qρ+ur <= 2-u` and `(1-u)/(2-u)` is concave, `Y >= (1-2r)(1/2-0.3125u)`. Add up. ∎

## 4. The energy

In [C] take two distances, `a = 0.13` and a `β_C` that is constant on each block. Let `m_1, m_2` be the binomial numbers of [C] with `d` and `dD` trials, `R(m) = (m+β_C)/(m+β_C(m+1))`, `w = max(0,λ_2-m_1/d)`, and

    κ_0 = 1-(1-λ_2)/(1-a),     r_* = E[wR(m_1+m_2)]/(λ_2-a),     Γ_* = 2β_C d/D,     ε = (4/(1-a)) E max(0,m_1/d-λ_2).

**Lemma 3.** Let `d_0 <= d <= d_1`. Let `λ, κ_0, r_*, Γ_*, ε` belong to `d_0`, and let `κ_1` be `κ_0` for `d_1`, plus `ε/4`. Then on every layer `L >= C_*(v)λ_2N - o(N)` for the degree `d`, with

    C_*(v)  =  (κ_0(1-c)-ε) / (2λ(1+κ_1Γ_*c)),        c = r_*+v(1-r_*).

*Proof.* In [C] `κ` is `κ_0+ε/4`, since `max(0,x) = x+max(0,-x)`. If one leaves out one of `d+1` coins at random, the conditional mean of the share of heads stays the same. So by Jensen's inequality the mean of a convex function of `m_1/d`, or of `m_2/(dD)`, falls with `d`. And `λ_2` grows with `d`. So `ε` falls. `κ_0/λ_2 = (1-a/λ_2)/(1-a)` grows. `Γ <= Γ_*`, because `q <= 2dm/D` in [C], and `Γ_*` falls. The `r` of [C] is at most `r_*`, because `E w >= λ_2-a`. And `r_*` falls: for fixed `λ_2` the function `wR` is convex in each of the two shares, being a product of falling convex functions `>= 0`, and for fixed shares `R` falls with `d`. For fixed `d` the derivative of `r_*` in `λ_2` has the sign of

    E[1[m_1/d < λ_2] R](λ_2-a) - E[wR]  =  E[1[m_1/d < λ_2](m_1/d-a)R]  <=  E[(m_1/d-a)R]  <=  0,

since `λ_2 > a` and `R` falls in `m_1`. Put all this into the formula of [C]. ∎

## 5. The condition

By [W] and Lemma 2, `h(u) >= V(Qu-Ru²)` for `u <= 0.4`, if `Q <= (h_1+ρG_0)/V` and `R >= ρG_1/V`. Let `u_c` be the smaller root of `Qu-Ru² = 1`. In the table it is below `0.4`, so `h(u) >= V` for `u >= u_c`. In [F], section 2, put `min(V, V(Qu-Ru²))`, and `V` for `u >= u_c`, in place of `min(2λ_2, u h_1)`; only that it is continuous and at most `h` and `2λ_2` is used there. So what the cards lack after the first half of the time is, in the notation of [F], section 3,

    θ(v)  =  integral over [v,u_c] of (1-Qu+Ru²) du  <=  θ_0 - v + Qv²/2,      θ_0 = u_c - Qu_c²/2 + Ru_c³/3,

for `v <= u_c`, and 0 above. As in [F], section 5, all layers `k >= ρ_0N` disappear in the second half if `C_*(v) > θ(v)` for `0 <= v <= u_c`; for `v >= u_c` [T] is enough.

**Lemma 4.** Write `C_*(v) = C_0(1-ξv)/(1+ζv)`, that is `C_0 = C_*(0)`, `ξ = κ_0(1-r_*)/(κ_0(1-r_*)-ε)` and `ζ = κ_1Γ_*(1-r_*)/(1+κ_1Γ_*r_*)`. Let `f(v) = 1-ζθ_0-ξC_0 + v(ζ-Q/2) - v²Qζ/2`. If `C_0 > θ_0`, `f(0) > 0` and `f(u_c) > 0`, then `C_*(v) > θ(v)` on `[0,u_c]`.

*Proof.* `(1+ζv)(C_*(v)-θ_0+v-Qv²/2) = C_0-θ_0+vf(v)`, and `f` is concave. ∎

**Blocks.** For `d_0 <= d <= d_1` take

    Q = h_1(d_0)/V(d_0) + ρ(d_0)G_0(d_0)/V(d_1),        R = ρ(d_1)G_1(d_1)/V(d_0).

This is allowed, because `h_1/V`, `G_0`, `G_1` and `V` grow with `d` for `20 <= d <= 64`:

* *`h_1/V`.* Write `𝒟` for `d` times the derivative in `d`. `𝒟 log h_1 = d/(D log D)+2/(d-2)`, and `𝒟 log λ_2 = μ(d-2)/(2Dλ_2)` with `μ = 1-λ_2`. Both fall. The first is above `0.367` for `d <= 32` and above `0.276` for `d <= 64`; the second is below `0.367` from `d = 20` on and below `0.259` from `d = 32` on.
* *`G_0`.* `σ <= 0.0555`, so the derivative of `α` in `σ` is below `2.7-2log(1/σ) < -3`, and `α` grows with `d`. It is positive. The rest of `G_0` is `0.3767 - 2.1534r + 0.7/D - 4.456r/D`, which grows.
* *`G_1`.* The derivative of `α-0.6β` in `σ` is below `-2.6`, and the derivative of `σ` in `d` is `-(d+1)/D³ < -1/D²`. So `ρ(α-0.6β)` grows by more than `2.4/D²` per degree. The other part falls by at most `0.3125·4.456/D² < 1.4/D²`.

| degrees | `β_C` | `Q` | `R` | `u_c` | `κ_0` | `r_*` | `Γ_*` | `C_0 > θ_0` | `f(0)` | `f(u_c)` |
|---|---|---|---|---|---|---|---|---|---|---|
| 20 | 7 | 2.9206 | 0.8783 | 0.3876 | 0.49897 | 0.13980 | 14.737 | 0.18759 > 0.18526 | 0.234 | 0.193 |
| 21 | 7 | 2.9391 | 0.8738 | 0.3841 | 0.51043 | 0.13842 | 14.700 | 0.18789 > 0.18380 | 0.229 | 0.195 |
| 22 to 23 | 7 | 2.9476 | 0.8784 | 0.3830 | 0.52115 | 0.13722 | 14.667 | 0.18625 > 0.18326 | 0.218 | 0.195 |
| 24 to 27 | 8 | 2.9662 | 0.8829 | 0.3802 | 0.54062 | 0.12170 | 16.696 | 0.18396 > 0.18199 | 0.113 | 0.189 |
| 28 to 34 | 8 | 3.0088 | 0.8778 | 0.3730 | 0.57338 | 0.11888 | 16.593 | 0.18206 > 0.17888 | 0.093 | 0.195 |
| 35 to 48 | 8 | 3.0695 | 0.8679 | 0.3631 | 0.61701 | 0.11608 | 16.471 | 0.17904 > 0.17460 | 0.073 | 0.204 |
| 49 to 64 | 8 | 3.1852 | 0.8315 | 0.3451 | 0.67496 | 0.11365 | 16.334 | 0.17923 > 0.16682 | 0.078 | 0.220 |

`ε` is below `10^{-6}` everywhere. All numbers are values of the formulas above, calculated with 45 digits; lower bounds are rounded down and upper bounds up. So the conditions of Lemma 4 hold in every block.

## 6. The end

The layers with few cards, the rare event and the lower half are as in [F], sections 5 and 6. ∎
