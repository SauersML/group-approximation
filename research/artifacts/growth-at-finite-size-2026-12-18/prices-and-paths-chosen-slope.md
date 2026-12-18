# Prices, detours, and where the path is, at a chosen slope

*The author of the plan, an AI agent, 17 December 2026, by hand, nothing computed, **second version**. Sections 1 to 3 are proofs, given the first two pages (`choose-the-slope.md`, `values-from-a-point-chosen-slope.md`, called [C33] and [P33]). **The first version of Sections 1 to 4 was read line by line by an AI agent without a part in it: correct, with sentences to add; these are in.** No person has checked it. No search for earlier work, so nothing is called new.*

*"The plan" is `research/artifacts/one-constant-at-every-parting-plan-2026-12-17.md`; its form for general prices is not in this repository. In this copy Section 4 has a statement only, and a list of what was left is left out.*

*What it is for.* The plan uses the parabola as the price of a way. At a chosen slope the price is another convex function, one for each scale. Here is what replaces "Cauchy and Schwarz", and with it (T\*) and Lemma A of Part 4.

**The reason.** A detour is cheap only if the price is nearly linear there, that is, if a small change of slope gives a large change of direction. This is nearly a corner. By Lemma 2 of [P33] there is none near `u`, on any scale. So a detour that is a fixed share of the way costs a fixed share of the whole price.

*(Where the bend is small, detours are dear, not cheap. The only danger is much bend on a short interval of slopes.)*

## 1. Prices
`u` is a slope with (R1), (R2), (R3) as in [P33], and `a_t` the own scale. `l(t) = a_t^(-2)` is the natural width, `n(t) = a_t^(-1)` the natural height; so `n(t)² = l(t)`. Places are measured from the characteristic line of `u`. For a rate `r` of displacement let `w(r)` be the slope with `|v'(w(r)) - V| = |r|`, on the side that belongs to the sign of `r`. The price of a displacement `d` in the time `t` is
`P_t(d) = tψ(d/t)`, `ψ(r) = ∫ |x-u| μ(dx)` over the slopes between `u` and `w(r)`.
This is `P_T(D)` of [P33]. `ψ` is convex, `ψ(0) = 0`, and `|ψ'(r)| = |w(r)-u|`. Prices along a straight line add up exactly.
(1) `c|r|·|w(r)-u| <= ψ(r) <= |r|·|w(r)-u|`. *The upper half is clear, the lower one is in the proof of Theorem 3 of [P33].* So `ψ((1+ε)r) <= (1+ε)^C ψ(r)`.
(2) *For `|d| = D l(t)`, `D >= 1`:* `cD^(1+1/m) <= P_t(d)/n(t) <= CD^(1+1/γ)`. *Proof.* `|r| = Dl(t)/t = Dμ_u(a_t)`, and by (R3) `μ_u(|w(r)-u|)` is `|r|` up to constants. So by (R1), (R2) `|w(r)-u|/a_t` lies between `cD^(1/m)` and `CD^(1/γ)`. Multiply. ∎
(3) *For `t' <= t`:* `l(t)/l(t') <= t/t'`, `l(t)/l(t') <= C(t/t')^(2/(2+γ))`, `n(t')/n(t) <= C(t'/t)^(1/(2+m))`. *The first one holds since `μ_u` is monotone, the others are (1) of [P33].*

## 2. Detours
**Lemma 5.** *For each `η > 0` there is `c_η > 0`: if `|h| >= η(|r|+|h|)`, and these rates are small, then*
`ψ(r+h) + ψ(r-h) - 2ψ(r) >= c_η ( ψ(r+h) + ψ(r-h) )`.
*Proof.* Let `h > 0`, and `s = max |w(r')-u|` over `|r'| <= |r|+h`. By (R3), (R1) `|r|+h >= cμ_u(s)`. The left side is the integral over `0 < x < h` of `ψ'(r+x) - ψ'(r-x)`, so at least `(h/2)( ψ'(r+h/2) - ψ'(r-h/2) )`. The bracket is the length of the interval `I` of slopes between `w(r-h/2)` and `w(r+h/2)`, and `μ(I) = h >= ηcμ_u(s)`. By Lemma 2 of [P33] an interval of slopes within `s` of `u` that is shorter than `κs` has mass below `ηcμ_u(s)`. So `|I| >= κs`, and the left side is at least `hκs/2 >= (ηκ/2)(|r|+h)s`. By (1) the bracket on the right is at most `2(|r|+h)s`. ∎
*The same for two ways of different durations `t_1`, `t_2` with `t_1/t_2` between `1/C` and `C`:* `t_1ψ(r_1) + t_2ψ(r_2) - (t_1+t_2)ψ(r) >= c_η(t_1ψ(r_1) + t_2ψ(r_2))`, if `r` is the mean rate and `|r_1-r| >= η(|r|+|r_1-r|)`.

## 3. All places and all times at once
Limits `N -> ∞`, upside down, so values are maxima, as in the plan. Along a sequence of sizes the price functions, in natural units, converge too; all constants are those of (R1) to (R3) and of Lemma 2, so they are common to all limits and all scales.

> **(T′)** *For each `ε > 0` and each layer `j` let `ξ_j` be the smallest number `>= 1` for which the two bounds below hold for all pieces in this layer. These numbers are independent, and* `P(ξ_j > x) <= C_ε exp(-cx^c)`. *The bounds: every piece in layer `j` from `y` to `z` in any time `s` has a value between*
> `-(1+ε)P_s(z-y) - n(2^j) ξ_j λ^Q` *and* `-(1-ε)P_s(z-y) + n(2^j) ξ_j λ^Q`, `λ = log(2 + (|y|+|z|)/l(2^j))`.

*Proof.* It is enough to bound the law of `ξ_j`, and for this one may look at noise beyond the layer. As Theorem 2 in agent 2's `values-from-a-point-parabola`, with Theorem 3 of [P33] for fixed places. Two things are different.
*From below.* The way goes through grid places next to the straight line, at times that approach both ends dyadically. A part of duration `d` has the displacement `rd + e`, `|e| <= Cl(d)`. Then
(4) `dψ(r + e/d) <= (1+ε)dψ(r) + C_ε n(d)`:
if `|r|d >= C(ε)l(d)`, then `|e|/d <= ε'|r|`, and (1) gives it; otherwise the left side is at most `C_ε n(d)` by (2). By (3) the numbers `n(d)` add up to at most `Cn(s)`. The list of grid places is one for the whole layer. So let the parts have durations `2^(j-k)`; each costs at most `C n(2^(j-k))( M + k + λ )^Q` for all pairs of grid places at once, except with probability `C exp(-cM²)`. For a piece of a duration `s` far below `2^j` this counts `k >= log_2(2^j/s)` only; by (3) `n(s) log^Q(2^(j+1)/s) <= Cn(2^j)`, and one can add over `k`.
*From above.* `K(y,t;z,t') <= K(y_-,t_-;z_+,t_+) - K(y_-,t_-;y,t) - K(z,t';z_+,t_+)`, with `y_-`, `z_+` on the grid next to the same straight line, at times of a fixed list, all durations of order `s`. The first value belongs to a list; the others are bounded from below by the first part. The prices are those of one line, up to (4); for the first value (4) is needed from below, and follows from (4) with `r + e/d` for `r` and `-e` for `e`. As the prices add up along the line, what is left is `-P_s(z-y)`, up to `Cε P_s(z-y) + C_ε n(2^j)(...)`: the durations are all of order `s` and the rate is the same, so an error `ε·(price)` of the long piece is at most `Cε` times the price of the short one. ∎
*On the good side there is more.* A value above 0 by `xn(t)`, for any fixed pair of places, has probability at most `C exp(-cx^(4/3))`: [T] with the tilt `a = c x^(1/3)a_t`, since `t a ω(a) <= Cx^((1+m)/3) n(t) <= xn(t)`; the straight edge of slope `u` through the start lies below the wedge everywhere, so the distance plays no part. *This is needed where exponential moments of the best value are used,* as in Step 2 of agent 3's page.

## 4. Where is the path?
As in Part 4 of the plan: `p` is the origin, a path goes through it and loses at most `n(1)` against the best one with its ends, `Y(t)` is its place, `D_j = |Y(2^j)|/l(2^j)`.

**Lemma A′.** `D_j <= C sum over j' <= m of 2^(-c|j-j'|) ξ_(j')^C + C2^(-c(m-j)) D_m`.
*Quoted; its proof is not in this repository.*
