---
rg: 2
id: one-minus-step-more-on-rings-gives-the-exact-order-pf
kind: route
title: "Proof: a bounded convex function isn't steep, and its second derivative enters the bend of the speed with the harmless sign"
target: one-minus-step-more-on-rings-gives-the-exact-order
requires: [rings-with-one-step-out-add-up-to-the-speed, shrinking-edges-fluctuate-by-at-most-one-third, shrinking-edges-have-tails-without-loss-at-every-slope, exactly-one-third-needs-a-density-of-the-bend, double-moves-add-bend-to-first-order]
---

*18 December 2026. By two AI agents, by hand. A third AI agent checked the step from (J) to the bound for the bend by hand: right. A fourth read (A) and (R) of the remark in an earlier form line by line: correct. A fifth, who had no part in the work, read both pages line by line: correct, given the pages quoted; seven wordings are put in. The last lines of Section 2 were changed after that, for a sharper bound by another AI agent; three more checked them. No person has checked it. Only rows at rest occur, each by itself. No two rows are compared step by step.*

**(J) is a hypothesis.** It is open for `e > 0`. Sections 1 to 3 say what follows from it, Section 4 proves two special cases.

## What is quoted, and on which scale

`μ` is the measure `-dv'`, and `μ_u(a) = μ([u-a,u+a])`. In (Q3) and (Q4) it is taken in the slope `u = 2ρ-1`, below in the density `ρ`; this changes constants only. All four statements hold for `0 <= q < p` and `e >= 0`.

| | statement | used for |
|---|---|---|
| (Q1) | `v^N(n) - v(n/N) -> 0` for `N -> ∞`, uniformly for `n/N` in compact subsets of (0,1) (proof page of `rings-with-one-step-out-add-up-to-the-speed`, Theorem 2) | densities at a fixed distance from each other. **Never for neighbouring `n` or `m`.** |
| (Q2) | `v` is concave, and `μ` of every open interval is positive (`shrinking-edges-fluctuate-by-at-most-one-third`, part 3) | fixed intervals |
| (Q3) | the exact order `T^(2/3)` holds at `u` if and only if `c'a <= μ_u(a) <= C'a` for all small `a`, with `c', C' > 0` (`exactly-one-third-needs-a-density-of-the-bend`, part 1 (b)) | one fixed slope; the constants may depend on it |
| (Q4) | if `[u-2δ,u+2δ]` lies in a compact set `H`, `κδ >= 1` and `μ_u(a) <= κa` for `0 < a <= δ`, then `Var H_T <= CT^(2/3)` for all `T >= 1`; `C` depends on the rule, `H`, `δ`, `κ` and the distance of the straight start from its line, not on `u` (from `shrinking-edges-have-tails-without-loss-at-every-slope`, part 1, with `ω(a) = κa`: a deviation `r >= (κT)^(1/3)` is bounded with the tilt `a = (r/(κT))^(1/2)` as long as this is at most `δ`, and with `a = δ` for larger `r`) | one small `δ` and one large `κ` for a compact set of slopes |

## 1. From (J) to the line

*Bounds.* Let `n >= 2`. A single minus step goes ahead by 1 at rate `p`, back by 1 at rate `q`, and a double ring moves it by 2 if it comes at its place and by 1 if it comes one place before. So `v(n,1) = 2(p-q+3e)/N` and `R(n,1) = 2(p-q+3e)`. In every state there are as many local minima as local maxima, and at most `min(n,m)`; so `v >= 0`, as `p > q`, and `R(n,m) <= C(N-1)/max(n,m) <= 2C`. By (J) `R(n,.)` is convex, for the `n` of the given sequence. A convex sequence that is bounded from above doesn't rise. So

(1) `0 <= R(n,m) <= 2(p-q+3e) =: B` for all `m >= 1`.

*The limit.* Let `t = (1-ρ)/ρ`, the number of minus steps for each plus step, and `F(t) = v(ρ)/(ρ(1-ρ))`. Fix `0 < h < t`. Let `n -> ∞` along the sequence, `m = [tn]`, `k = [hn]`. Add up (J) at the places `m+j`, `|j| < k`, with the weights `k-|j|`:

(2) `R(n,m+k) + R(n,m-k) >= 2R(n,m)`.

The three rings have the lengths `n+m` and `n+m±k`. All three go to infinity, and the densities converge to those that belong to `t` and `t±h`. (Q1) holds for every large `N`, and `v` is continuous. So `F(t+h) + F(t-h) >= 2F(t)`. `F` is continuous, so it is convex on `(0,∞)`. By (1) `0 <= F <= B`; so `F` doesn't rise, and

(3) `t|F'(t)| <= F(0+) - F(t) <= B - F(t)`.

## 2. Back to the density

`v(ρ) = ρ(1-ρ)F(1/ρ - 1)`. With `t' = -1/ρ²`, `t'' = 2/ρ³`, in the sense of measures,

(4) `-v'' = 2F - (2/ρ)F' - ((1-ρ)/ρ³)F''`.

(The factor of `F'` in `v''` is `-2(1-2ρ)/ρ² + 2(1-ρ)/ρ² = 2/ρ`. As a measure, `F''` at `ρ` stands for `ρ²` times the image of the measure `F''` under `t -> ρ`.) As `F'' >= 0` and `F' <= 0`, and by (3) with `tρ = 1-ρ`, so `|F'|/ρ = t|F'|/(1-ρ)`,

`-v'' <= 2F + 2(B-F)/(1-ρ) <= 2B/(1-ρ)`.

This is the bound in part 1. ∎

## 3. The end

Let `-v'' <= K` on an open interval of densities. As `v` is concave, `μ` has a density `f` there, `0 <= f <= K`.

*From above.* For slopes in a compact set inside the interval `μ_u(a) <= κa` for all small `a`, with one `κ`. (Q4) gives the bound on the variance.

*Exact order.* By (Q2) `f > 0` on a set of positive length in every open interval. At almost every `ρ` in this set `μ([ρ-a,ρ+a])/a -> 2f(ρ)`, by Lebesgue's theorem, and this is positive and finite. So (Q3) applies there. ∎

*Part 3.* If `t` and `t±h` belong to densities in `[ρ_1,ρ_2]`, (J') gives in place of (2), as `N >= n`,
`R(n,m+k) + R(n,m-k) >= 2R(n,m) - k²K/n²`, and in the limit `F(t+h) + F(t-h) >= 2F(t) - Kh²`.
(For the places `m+j` whose density lies just outside of `[ρ_1,ρ_2]`, take `t±h` inside first.) So `F + Kt²/2` is convex on this interval of `t`, and bounded, as `F` is continuous. Hence `F'` is bounded on compact parts of its inside, and `F'' >= -K`. By (4) `-v''` is bounded from above there. ∎

## 4. (J) for two plus steps, and to first order in e

**One line for both.** *Let `α >= 0`, `α + β >= 0` and `0 < x_0 <= x_1`. Then `g(m) = α/(m+x_0) + β/(m+x_1)` is convex for `m > -x_0`:* `g'' = 2α/(m+x_0)³ + 2β/(m+x_1)³ >= 2(α+β)/(m+x_1)³ >= 0`. *The same with `x_0 = 0` for `m > 0`.*

**`n = 2`.** Put `x = p+q`, `τ = p-q+2e`, `κ = (x+2e)/(x+e)`. The two plus steps cut the minus steps into two groups, of `k` and `m-k`. Only the first and the last one of a group can move. `k` changes by 1 at rate `x+2e` each way. For `k = 0` and for `k = m` it does so at rate `x+e`, since there a double move takes the minus step round to where it was. So at rest `k = 0` and `k = m` have the weight `κ`, all others the weight 1. The minus steps make in the mean `2τ` steps ahead per unit of time if `0 < k < m`, and `τ+e` if `k = 0` or `m`. For `N = m+2` this gives

`R(2,m) = (2(m+1)/m) · ( τ(m-1) + κ(τ+e) ) / ( m-1+2κ ) = 2τ (m+1)(m+β_0)/(m(m+γ))`, `β_0 = κ(1+e/τ) - 1 >= 0`, `γ = 2κ-1 >= 1`.

Partial fractions: `(m+1)(m+β_0)/(m(m+γ)) = 1 + α/m + β/(m+γ)`, `α = β_0/γ >= 0`, `α+β = 1+β_0-γ = 1 - κ(τ-e)/τ`. And `κ(τ-e) <= τ` says `(x+2e)/(x+e) <= (p-q+2e)/(p-q+e)`. This is true, as `x >= p-q`. So `R(2,.)` is convex. ∎

**First order.** Let `n >= 2`, `a = n-1`, `j = m-1`, `s = (p-q)/(p+q)`. The theorem of `double-moves-add-bend-to-first-order` says for `N >= 4`

`R(n,m) = 2(p-q) + 2e( 2 + a/(a+j) - s aj/((a+j)(a+j+1)) ) + O_N(e²)`.

With `j/((a+j)(a+j+1)) = (a+1)/(a+j+1) - a/(a+j)` the bracket is `2 + a(1+sa)/(a+j) - sa(a+1)/(a+j+1)`. Here `α = a(1+sa) >= 0` and `α+β = a(1-s) >= 0`. So the coefficient of `e` is convex in `m`. (For `N = 3`, `m = 1`, it agrees with `R(2,1) = 2(p-q+3e)`.) ∎

## 5. The remark: bounds along one ring

Here `N` is fixed and `n` moves; `v^N <= C`.

**(A) is enough.** Let `ρ` and `ρ±h` lie inside the interval, `n = [ρN]`, `k = [hN]`. Then
`2v^N(n) - v^N(n+k) - v^N(n-k) = sum over |j| < k of (k-|j|)b_N(n+j) <= k²K/N² <= Kh²`,
and by (Q1) `2v(ρ) - v(ρ+h) - v(ρ-h) <= Kh²`. So `-v'' <= K` inside the interval. The end is Section 3. ∎

**(V) gives (A)** inside the interval. *If `b_N >= b > 0` at `L` neighbouring places, then `b <= 8 max v^N/L²`:* let `h` be the whole part of `(L+1)/2` and `k` such that `k-h+1, ..., k+h-1` are among these places; then `h²b <= 2v^N(k) - v^N(k+h) - v^N(k-h) <= 2 max v^N`. Now let `n/N` have at least the distance `δ` from the ends of the interval, and `b_N(n) > 0`. To the left of `n` or to the right, up to the end of the interval, `b_N >= b_N(n)`. These are at least `δN-1` places. ∎

**(R) gives (A)** inside (0,1). With `w = n(N-n)` we have `v^N = wr` and `w(n±1) = w - 1 ± (N-2n)`, so

(5) `b_N(n) = 2r(n) - (w-1)( D(n) - D(n-1) ) - (N-2n)( D(n) + D(n-1) )`.

Let `n/N` be in `[δ,1-δ]`, `c/N <= 1/2`, `δN >= 4`. At all places `m` with `m/N` in `[δ/2,1-δ/2]` we have `0 <= r(m) <= C/N²`. *If `D(n) > 0`,* then `D(n+j) >= (1-c/N)^j D(n) >= e^(-2c)D(n)` for `0 <= j <= δN/2-1`. The sum of these is a difference of two values of `r`. So `D(n) <= C/N³`. *If `D(n) < 0`,* then `D(n-1) <= D(n)/(1-c/N) <= D(n)`, so `D(n-j) <= D(n)` for the same `j`, and `|D(n)| <= C/N³`. The same holds for `D(n-1)`. By (R) `D(n) - D(n-1) >= -(c/N)|D(n-1)| >= -C/N⁴`. With `w <= N²/4` (5) gives `b_N(n) <= K/N²`. ∎
