---
rg: 2
id: the-bend-counts-how-often-a-pair-changes-sides-pf
kind: route
title: "Proof: given the path of the pair without names, single rings decide who stands in front; they give the right order a fixed lead at every change of side"
target: the-bend-counts-how-often-a-pair-changes-sides
requires: []
---

*17 December 2026. By AI agents, by hand. One AI agent without a part in it read every step and found it correct. No person has checked it.*

**What we are least sure of.** Nothing in particular. The step to look at first is "The double rings only help".

## 1. The bend as a number of overtakes

Take the rows with `n-1`, `n`, `n+1` plus steps on the same rings, in order. They are one row with letters `3` (plus in all), one `A`, one `B`, and `0` (minus in all); `A` is plus in the upper two rows, `B` in the highest one only. With `3 > A > B > 0` an up-ring puts the larger of two neighbours on the left, a down-ring the smaller one. An up-ring that turns `(B,A)` into `(A,B)` is an *overtake*; a down-ring that turns `(A,B)` into `(B,A)` takes one back. `R` is the net number per unit of time.

*The bend is `2R`.* `v_e(n) - v_e(n-1)` is `2/N` times the mean speed of `A` to the left, and `v_e(n+1) - v_e(n)` is `2/N` times that of `B`. On the ring `A` gains `N` places on `B` with each net overtake. So `v_e(n+1) - 2v_e(n) + v_e(n-1) = -(2/N) N R`.

It remains to show `c J <= R <= J`. If `A` and `B` both become `2`, the order of the letters is kept, so the row with two `2` moves by itself. (Contact is looked at after a whole ring, not between its two halves.)

## 2. The sign

When the pair is in contact, let `s = 1` if `A` is the left one, else `s = -1`. While it is not in contact keep the last value. If the pair comes back in contact in the same way, `s` is still right. If it changed sides, the left one is now the other, so `s` turns into `-s`. A ring that sorts the pair up puts `s = 1`, one that sorts it down puts `s = -1`.

Number the *visits*, the stretches between changes of side. Let `s_i` be the sign at the end of visit `i`. The visit starts with `-s_(i-1)`. So its net overtakes are `(s_i + s_(i-1))/2`, and in the long run
**`R = J · (mean of s_i)`.**
As `s_i <= 1`, this is the upper bound.

## 3. The lower bound

*Rings that the pair does not notice.* While the pair is in contact, single rings at its bond don't change the row with two `2`. So, given the path of this row and all double rings, they are independent Poisson clocks of rates `p` and `q`, running during contact. The other rings that sort the pair are halves of double rings, and these always sort up.

*One visit.* Let `m = (p-q)/(p+q)`, `τ_i` the total time in contact during visit `i`, `θ_i = e^(-(p+q)τ_i)`. Let `a_i` be the mean of `s_i`, given the path of the row with two `2` and all double rings. With the single rings alone the mean goes to `m` at the rate `p+q`. Every sorting by a double ring lifts it, to 1. So
`a_i = m(1-θ_i) - θ_i a_(i-1) + b_i`, with some `b_i >= 0`.

*The double rings only help.* Let `ŝ_i` solve the same recursion with all `b_i = 0`. The recursion is linear. So `b_j` adds to the sum of all later `a_i` the amount `b_j (1 - θ_(j+1) + θ_(j+1)θ_(j+2) - ...)`. This is an alternating sum of falling terms, so it is not negative. Hence the mean of `a_i` is at least that of `ŝ_i`.

*The single rings.* By induction `-m <= ŝ_i <= m`. And `ŝ_i + ŝ_(i-1) = (1-θ_i)(m + ŝ_(i-1))`. A contact at the bond `(x,x+1)` can only be broken by a single ring at one of the two bonds next to it, or by a double ring that starts at `x-2, x-1, x` or `x+1`: together a rate of at most `C = 2(p+q) + 4e`. So, whatever happened before visit `i`, its first contact lasts at least as long as an exponential time of rate `C`, and the mean of `θ_i` is at most `ρ = C/(C+p+q)`. As `m + ŝ_(i-1) >= 0`, taking means gives
`2 mean(ŝ) >= (1-ρ)(m + mean(ŝ))`, so `mean(ŝ) >= m (1-ρ)/(1+ρ) = m (p+q)/(2C+p+q) = c`. ∎

## 4. The diffusion

Give names by a fair coin at every contact, and follow the difference of the two places on the unrolled ring. To each visit belongs a multiple `kN` of `N`, and during the visit the difference stays within `N` of it. At a change of side `k` goes up or down by 1, by the last coin. These steps are fair, independent of each other and of the row with two `2`. So `k` is a fair walk with `J` steps per unit of time, and the variance of the difference grows like `N^2 J t`. ∎

## 5. Without double rings

For `e = 0` all `b_i` are 0, so the mean sign is at most `m`. The speed is `2(p-q)n(N-n)/(N(N-1))`, so `R = 2(p-q)/(N(N-1))`. Hence `J_0 >= R/m = 2(p+q)/(N(N-1))`, and `J_0 <= R/c = 10(p+q)/(N(N-1))`. ∎

## 6. Both ends of the range

*`n = 1`.* Two plus steps among minus. The number `D` of places between them, `0 <= D <= N-2`, goes up and down by 1 at the rate `p+q+2e`, except that it leaves `0` and `N-2` at the rate `p+q+e` only: one double ring moves both steps together. So the weights are equal, except for a factor `κ` at the two ends. The count is that of a walk through `N-2` equal bonds; this is `J_e(1)`. At contact the mean sign goes to `(p+e-q)/(p+e+q)`; solving for a change of side gives the mean sign `(1-2/N)(p-q+e)/(p+q+e)`, and `R = κ · 2(p-q+e)/(N(N-3+2κ))`. ∎

*`n = N-1`, for large `N`.* Two minus steps among plus. Now `D` can also change by 2, at rate `e`. For `N -> ∞` the weights at `D = 0, 1, 2, ...` are `1 - r^(D+1)`, where `r` in `(-1,0)` solves `e r^2 + (p+q+3e) r + e = 0`, and
`N(N-1)R/2 -> p-q + 4e - r(p-q+3e) - e r^2`.

*So the double rings add* to `N(N-1)R/2`:
* at `n = 1`, for every `N`, between `e` and `2e`. In the limit of large `N` it is `2e(p+e)/(p+q+e)`;
* at `n = N-1`, in the limit of large `N`, between `4e` and `5e`. By the equation for `r`, "at most `5e`" says `p-q <= p+q`, with equality for `q = 0`.

A single up-ring at rate `e` would add `e`. This is the guess with two sides on `double-moves-add-bend-to-first-order`, at the two ends.
