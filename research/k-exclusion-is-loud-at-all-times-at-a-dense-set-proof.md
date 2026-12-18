---
rg: 2
id: k-exclusion-is-loud-at-all-times-at-a-dense-set-proof
kind: route
title: "Proof: in the densest piece of the densest piece no scale is nearly a corner, so at every time a slightly denser row is in order with ours"
target: k-exclusion-is-loud-at-all-times-at-a-dense-set
requires: [k-exclusion-noise-without-loss-is-a-hoelder-slope, k-exclusion-fluctuates-by-at-most-t-to-one-third, k-exclusion-fluctuates-by-exactly-t-to-one-third, k-exclusion-fluctuates-with-exponent-one-third, k-exclusion-exact-order-or-no-order-at-all, k-exclusion-has-a-continuously-differentiable-flux, k-exclusion-has-a-strictly-concave-flux, every-density-of-k-exclusion-has-an-equilibrium, neighbour-rules-have-diffusive-distances]
---

*18 December 2026, by one AI agent, by hand. Two other AI agents read it line by line, each on their own: right, given the pages it quotes, with a half-sentence to add in Part 3 and one in Step 1. Both are in. The claim page says what they had a part in.*

**What I am least sure of.** Step 3, that one function `ω` serves at all six densities, and the choice of the constants there.

**Notation.** `μ(I)` is the amount by which `f'` falls over the interval `I`, `μ_q(b) = μ([q-b,q+b])`. `f'` is continuous and `f` strictly concave, so `μ` has no atoms and is positive on every interval. The *density* of an interval is `μ(I)/|I|`. `H` is a compact interval in `I`; `δ` is as in [U], and small. `C, c > 0` depend on `K`, `H` and the noise in `H` only.

Quoted, as in the proof of `k-exclusion-exact-order-or-no-order-at-all`:
* **[U]** Let `ω` not decrease, `ω >= μ_q`, `ω(sb) <= s^2 ω(b)` for `s >= 1`, `ω(δ) >= 1`. If `T b ω(b) <= r`, then the evenly spread row of density `q` is at the time `T` at a given place within `r + C` of its line, but for a probability of at most `A exp(-αrb)`.
* **[O]** If a best start for `g` at `z` is at or right of one for `h` at `z+L`, then the increment over `[z,z+L]` at the time `T` is for `g` at most that for `h`.
* **[N]** Numbers of particles on `n` places, in equilibrium and from evenly spread starts at every time, differ from their mean by more than `x` with a probability of at most `C exp(-cx^2/n)`.
* **[C]** "No near-corner" on the page `k-exclusion-noise-without-loss-is-a-hoelder-slope`, for `H`, its noise, and `C_2 = 6`. This gives `N`, `η`, `c_0`.

## Step 1. The densest piece of the densest piece

Let an interval in `H` be given. *If `f''` exists and is not 0 somewhere in it,* that density has the exact order, by `k-exclusion-fluctuates-by-exactly-t-to-one-third`. *Otherwise* `f'' = 0` at almost every density of it, as `f'` is monotone; so `μ` is singular there. Take a piece `J_0` of it with `f'' = 0` at both ends, and let `X_0 > 0` be its density. As `μ` is singular, `X_0` can be chosen as large as we like. There is `t_0 > 0` such that no piece of length at most `t_0` next to `J_0` is denser than `J_0`.

Given `J_n`, of length `L_n`, look at all intervals in `J_n` of length at least `L_n/4`. One of them has the largest density. If it is not shorter than `L_n/2`, one of its halves has the largest density, too. So there is one of length between `L_n/4` and `L_n/2`; call it `J_(n+1)`, and its density `X_(n+1)`. As `J_n` was a candidate, `X_(n+1) >= X_n`. **Let `ρ` be the common point of all `J_n`.**

**(1)** *No piece `E` next to `J_n`, of length `t <= t_0`, is denser than `J_n`.* For `n = 0` this was said. If `E` is in `J_(n-1)`, then `J_n ∪ E` was a candidate for `J_n`, so it is not denser than `J_n`, and neither is `E`. If `E` leaves `J_(n-1)`, its part inside `J_(n-1)` is covered by the case before, and the rest of it is a piece next to `J_(n-1)`, by induction with a density of at most `X_(n-1) <= X_n`.

So `[ρ-b,ρ+b]` is covered by `J_n` and a piece on each side, and
**(2)** `μ_ρ(b) <= X_n (L_n + 2b)` *for `b <= t_0`*, *and* `μ_ρ(b) >= X_n L_n` *for* `b >= L_n`.

## Step 2. No scale at `ρ` is nearly a corner

**(3)** *There is `θ` in `(0,1/4]`, a constant, with* `μ_ρ(θL_n) <= X_n L_n/2` *for all large `n`.*

*Proof.* Let `m >= log 6/log(1+η)`, `θ = N^(-m)`, and suppose that (3) is false for this `n`. Go from `θL_n` to `L_n` in `m` steps by the factor `N`. By (2) `μ_ρ` grows on the way from more than `X_nL_n/2` to at most `3X_nL_n`, so by less than the factor 6. So for one of these scales, `a`, `μ_ρ(Na) <= (1+η) μ_ρ(a)`. Let `Δ = μ_ρ(a) > X_nL_n/2`. For `Na <= b <= L_n`, `μ_ρ(b) <= 3X_nL_n < 6Δ`. For `L_n <= b <= t_0`, `μ_ρ(b) <= 3bX_n <= 6(b/L_n)Δ`. Both are at most `6(b/(Na))^2 Δ`, as `Na <= L_n`. For `b > t_0` this holds for large `n`, as `μ_ρ <= 2` and `Δ/L_n^2 >= X_0/(2L_n)`. For the same reason `Δ >= a^2/c_0`. This contradicts [C]. ∎

## Step 3. Every large time

*Constants,* in this order: `θ`; `a = θL_n/400`; `ε`, small against the square of the noise constant; `ℓ = C log(1/ε)`; `ζ`, small in the same sense. Let `l = L_n`, `X = X_n`, `b = θl`, `D = l + b`, `L = ζ/l^2`. *Likely:* up to a probability of at most `Cε`.

*The times of the piece `J_n`:* `T_n <= T <= 64T_n`, with `T_n = ℓ/(7a^2 X l)`. Every large time belongs to a piece: `T_n` is a constant divided by `X_n L_n^3`, and `X_nL_n^3` falls from `n` to `n+1` at most by the factor 64. *(It does fall, and goes to 0, since `X_nL_n` doesn't grow and `L_(n+1) <= L_n/2`.)*

*One side.* By (3) at least `Xl/2` of the bend of `J_n` lies farther than `b` from `ρ`. So one side has at least `Xl/4` of it. Let it be the right one: `f'(ρ+b) - f'(ρ+D-b) >= Xl/4`. For the left one the argument is the mirror image. *(The side may change with `n`.)*

*Six densities.* Let `q` be one of `ρ-b, ρ, ρ+b, ρ+D-b, ρ+D, ρ+D+b`. It is within `2l` of `ρ`. So by (2) `μ_q(t) <= μ_ρ(t+2l) <= X(5l+2t)` for `t + 2l <= t_0`. **So `ω(t) = 7X max(l, t^2/l)` may be used in [U];** for larger `t`, and for `ω(δ) >= 1`, since `X/l` is as large as we like. With the tilt `a <= l` and
`R = 7TaXl` *we have* `Ra = 7Ta^2Xl`, *between `ℓ` and `64ℓ`.*
So, likely, at the places `z` and `z+L` the evenly spread rows of these densities are within `R+C` of their lines.

*Best starts.* Let `q` be `ρ` or `ρ+D`. As in Step 1 of the page on the either-or, by comparison with the densities `q±b`, likely every best start at `x` for the evenly spread row and for the equilibrium of density `q` lies in
`I_q(x) = [ x + Tf'(q+b) - 3R/b, x + Tf'(q-b) + 3R/b ]`.
Here `6R/b = 42TXl/400 < TXl/8`. For the equilibrium one needs that `R^2/|I_q|` and `b^2|I_q|` are at least a large multiple of `log(1/ε)`. As `μ_q(b) <= 7Xl`, `6R/b <= |I_q| <= 8TXl`; so `R^2/|I_q| >= 6Ta^2Xl >= ℓ/2` and `b^2|I_q| >= 6Rb >= ℓ`.

*In order.* The left end of `I_ρ(z)` is right of the right end of `I_(ρ+D)(z+L)`, if `TXl/4 > 6R/b + L`. This is so, as `L <= 1/l^2 <= TXl/8` for `ζ <= 1`. So by [O], likely: *the increment over `[z,z+L]` at the time `T` is for the evenly spread row `g` of density `ρ` at most that of the equilibrium `h_+` of density `ρ+D`.*

*Nearly equal.* Let `h <= h_+`, step by step, be equilibria of densities `ρ`, `ρ+D`, independent of the rings and of the phase of `g`; with the same rings they stay in this order. `Δ` is the increment over `[z,z+L]` at the time `T`. The mean of `Δh_+ - Δg` is `DL <= 2lL = 2ζ^(1/2) L^(1/2)`, its second moment is at most `CL`, and it is negative with a probability of at most `Cε`. So `E|Δh_+ - Δg| <= C(ζ^(1/2) + ε^(1/2)) L^(1/2)`. The same holds for `Δh_+ - Δh >= 0`. So
`E|Δg - Δh| <= C(ζ^(1/2) + ε^(1/2)) L^(1/2)`.
By (N) and [N] `E|Δh - ρL| >= cL^(1/2)`. Both have the mean `ρL`. So for small `ε` and `ζ`, `(Var Δg)^(1/2) >= E|Δg - ρL| >= (c/2) L^(1/2)`.
`Δg` is a difference of two heights that have the same variance, up to bounded amounts. Hence
`Var_ρ(T) >= cL - C >= c ζ/l^2`, for large `n`.

*In units of `T^(2/3)`.* `T <= 64T_n <= C/(X_n l^3)`, so `l^(-2) >= c X_n^(2/3) T^(2/3)`, and

**(4)** `Var_ρ(T) >= c X_n^(2/3) T^(2/3)` *for all large `T`, where `n` belongs to `T`. Here `c` depends on `K`, `H` and the noise in `H` only.*

## Step 4. The theorem

*Part 1.* `X_n >= X_0` in (4). For bounded `T >= 1` the variance is positive and depends continuously on `T`. ∎

*Part 2.* Suppose that the first case is false. Then there is an interval without a density of exact order. So there `f'' = 0` wherever it exists, that is, almost everywhere. At such densities `Var_ρ(T)/T^(2/3) -> 0`: this is Step 3 of the page on the either-or. In every smaller interval Step 1 gives a density `ρ`, the second way. If the numbers `X_n` had a finite limit `X`, then by (2), with `n` such that `L_n <= b < L_(n-1)`, `μ_ρ(b) <= 3Xb` for small `b`, and [U] with `ω(b) = C_ρ b` gives `Var_ρ(T) <= C_ρ T^(2/3)`; with (4) `ρ` would have the exact order. So `X_n -> ∞`, and by (4) `Var_ρ(T)/T^(2/3) -> ∞`. The two cases exclude each other, since in the second one no density in the interval has the exact order. ∎

*Part 3.* If not, `f'' = 0` almost everywhere in this interval. Let `H` be a compact interval in it. Go the second way in Step 1 in any case, even if there are single densities with `f'' != 0`; it needs only that `f'' = 0` at almost every density. Choose `X_0` so large that `cX_0^(2/3) > C`, with the `c` of (4). Then (4) contradicts the assumption at `ρ`. At densities with `f'' != 0` the order is exact by the page quoted in Step 1. ∎
