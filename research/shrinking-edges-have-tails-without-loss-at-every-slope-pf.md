---
rg: 2
id: shrinking-edges-have-tails-without-loss-at-every-slope-pf
kind: route
title: "Proof: two tilted edges stand guard at the sides of a tube, and they are edges of the same kind with a larger margin"
target: shrinking-edges-have-tails-without-loss-at-every-slope
requires: [neighbour-rules-have-diffusive-distances, shrinking-edges-fluctuate-by-at-most-one-third]
---

*17 December 2026. By one AI agent, by hand. Two other AI agents read it line by line, a third one read it after the one repair (for straight starts): correct. No person has checked it. Where the idea is from: see the claim.*

*Quoted:* [N] `neighbour-rules-have-diffusive-distances`; [S] `shrinking-edges-fluctuate-by-at-most-one-third`, Step 1 of its proof (speed, concavity, ordered straight edges). Lemma A is proved in full, as (ii) needs the same proof as (i).

## Words and what is used

The setting is that of the claim. `ρ = q/p`. *`g <= h` step by step*: each step of `g` is at most that of `h`; this stays so with the same rings. As `v'` does not increase, `|v(w_2) - v(w_1) - V(w_2-w_1)| <= ω(a)|w_2-w_1|` for `w_1, w_2` in `[u-a,u+a]`.

*Equilibrium of slope `w`:* take a straight edge of slope `w`, average its law over all shifts in a long interval and over all times in `[0,N]`, and let `N` go to infinity along a sequence. The limit `X` is invariant under shifts and in time; its steps have mean exactly `w`; its height grows in the mean by exactly `v(w)` per unit of time. If one starts with several straight edges that are ordered step by step, with the same rings, the limits are ordered step by step, too. (That there is only one for each slope is not used.)

*Increments.* For an equilibrium or a straight start `X` of slope `w` in `H`, at every time,

**(1)** `P( |X(y+x) - X(y) - wx| > r ) <= C exp(-cr^2/|x|)`, and by halving intervals `P( |X(y+x) - X(y) - wx| > M + λ(|x|-L)_+ for some x ) <= C exp(-cM^2/L) + C exp(-cλ^2L)`.

*Proof.* First a straight start. Shift it at random, so that the law at every time is invariant under shifts; the heights of two straight starts of one slope with the same rings differ by at most a constant, for ever. [N] bounds exponential moments of the distance from a minus step to the `k`-th next one, with constants that do not depend on the time. To pass from "seen from a minus step" to "seen from a place": the probability of an event at the first minus step after a place is the mean of (gap before it) times (indicator), divided by the mean gap; use Cauchy and Schwarz. For `r > 2|x|` the left side is 0. The bound passes to limits, so to the equilibrium. ∎

*Along the line:* `Y_w(t) = X_t(y_t) - X_0(y) - t(v(w) - wV)` for an equilibrium of slope `w`. Its mean is 0 up to rounding.

(2) stands for the condition (ω) of the claim.

## Lemma A. Two ordered edges

*Let `g <= h` step by step at time 0, and `l = min(g,h)`; same rings. Then for each `t`, each `k >= 1` and `n >= 1`:*
(i) `0 <= min(g_t,h_t) - l_t <= 2k` *at all places at once, except with probability `C_ρ ρ^(k^2)`;*
(ii) `l_t(z) = min(g_t,h_t)(z)` *at all places `z` with `|g_t(z) - h_t(z)| >= 2n`, except with probability `C_ρ ρ^n`.*

*Proof.* All heights at one place differ by even numbers. `h - g` does not decrease from left to right. If it does not change its sign, `l` is `g` or `h` for ever. Otherwise let it be 0 at a place `y`; `l = h` on the left, `l = g` on the right.
*Labels.* A *difference* is a step that is `-` in `g` and `+` in `h`. Number them from left to right so that `y` lies between 0 and 1. A ring moves differences, it creates and removes none and keeps their order. So at every time `N(z) = (h-g)(z)/2` is the number of the last difference left of `z`. As `g <= l <= h` step by step, `l` has at each difference a `+` (a *mark*) or a `-` (a *hole*). At time 0 the numbers `<= 0` are marks, the others holes. Counting from the right, `l(z) = g(z) - 2 #{marks > N(z)}` at all times. So
(3) `min(g,h)(z) - l(z) = 2 min(N,0) + 2 #{marks > N}`, `N = N(z)`.
Let `K` be the number of marks `> 0`; it is also the number of holes `<= 0`. For `N >= 0` the right side is at most `2K`, and 0 if no mark is beyond `N`. For `N < 0` it is `2 #{holes <= N}`, at most `2K`.
*How marks move.* A single ring on two neighbouring differences changes neither `g` nor `h`. In `l` an up-ring takes a mark from the number `i+1` to `i` if `i` is a hole, a down-ring takes it from `i` to `i+1`. So, given the whole history of `g` and `h` and all double rings, the marks perform an exclusion process on the numbers, with rates `p` to the left and `q` to the right, on bonds that are open at certain times. A double ring is two up-rings in a row and may move marks to the left. Say `η <= η'` if `η` has at most as many marks `> n` as `η'`, for each `n`. Up- and down-rings keep this order, and an up-ring only makes `η` smaller. So without the double rings the marks are at least as high, and we may leave them out: the events below get more likely.
*The count.* Let `E(η)` be the number of pairs (hole, mark) with the hole on the left. The weights `ρ^E` are reversible on each bond, and the start is the only state with `E = 0`, weight 1. The weights are invariant, so `P(η at time t) <= ρ^(E(η))`. The states are the partitions of the numbers `E`. `K >= k` means that the partition contains a square of side `k`; the weights of these add up to at most `ρ^(k^2) Π(1-ρ^j)^(-2)`. A mark beyond `n`, or a hole at or below `-n`, means a part, or a number of parts, of at least `n`; the weights add up to at most `C_ρ ρ^n`. ∎
*(For `q = 0` the minimum is kept exactly.)*

## Lemma B. The guards

*Let `X` be an equilibrium of slope `w`, and `W^+`, `W^-` equilibria of slopes `w+a`, `w-a`, with `W^- <= X <= W^+` step by step, all with the same rings. Let `X'` be another equilibrium of slope `w`, `X'_0(y) = X_0(y)`, which uses the rings of `X` within `L+3` of the line `y_t`, for `0 <= t <= T`, and any other rings elsewhere. Let `S = aL/64`, and suppose*
(4) `T |v(w±a) - v(w) ∓ Va| <= aL/8`;
(5) `X'_0 >= X_0 - R` *within `L` of `y`, `R >= 0` even;*
(6) *for each of the four edges: at time 0, within `L+3` of `y`, it differs from its line by at most `S`; and along the lines from `y`, `y-L`, `y+L` the `|Y(t)|` stay at most `S` for all `t <= T`.*
*Then `X'_T(y_T) >= X_T(y_T) - R`, except with probability `C_ρ ρ^S`. Here `aL` is larger than a constant.*

*Proof.* Raise `W^±` so that at time 0 they are at `y` higher than `X` by an even number next to `aL/2`. Let `l` start from `min(X_0 - R, W^+_0, W^-_0)`, with the rings of `X`.
*At the sides* `l <= X'`: `l <= W^+`, and on the line from `y-L`, and within 3 of it, `X' - W^+ >= aL - aL/2 - aL/8 - 4S - C > 0`, by (4) and (6). On the right the same with `W^-`.
*Inside:* `l <= X'` at time 0 by (5). Inside, both use the same rings, and a ring looks at most 3 places far. So `l <= X'` in the whole tube, at all times.
*In the middle at time `T`:* `W^± - X >= aL/2 - aL/8 - 2S - C >= 2S`. Apply Lemma A (ii) to `X - R` and `W^+`, then to their minimum and `W^-` (it is above `W^-` step by step): `l_T(y_T) = X_T(y_T) - R`. ∎

## Proof of part 1 in equilibrium

*Constants.* `η = 1/(4(m+1))`, `c_1 = δ 8^(-m-1)`; then `B`, large; then `C_3, c_3`; then `α <= c_3/2`; then `Λ`, large, and `A = e^Λ`. `C, c` may depend on the first four, not on `α, Λ`, and never on `u, ω`.

**Claim.** `P( |Y_w(T)| > r ) <= A exp(-α r a)` *if `|w-u| <= a <= δ`, `T >= 1`, `T a ω(a) <= r`.*

**Large deviations.** *For each `c' > 0`: `P(|Y_w(T)| > r) <= C exp(-cr)` for all `r >= c'T`, `|w-u| <= δ`.* For `r >= C_1T`, `C_1` large, count the rings at a place, and the at most `CT` steps of the line. For smaller `r` do the round below with the tilt `δ`, `L = B_1T` and `R` next to `c'T/64`, `B_1` large: (4) holds, and (6) by counting rings, except with probability `C exp(-cT)`. The median then lies within `c'T/4` of the mean, for `T` larger than a constant.
So the claim holds for `r >= c_1T`, if `α` is small. Let `r < c_1T`. From `ω(a) >= (a/δ)^m` we get `a^(m+1) <= δ^m r/T`, so `a < δ/8`. We may assume `αra >= Λ`. So `r`, `ra` and `T` are large, and `1/a <= r`.
Assume the claim for all times up to `T/2`.

**One round.** Let `L = Br/a`, `R` an even number next to `r/20`, and the tilt `a`; so `S = Br/64`. The slopes `w`, `w±a` have distance at most `2a <= δ` from `u`. (4): `T ω(2a) a <= 2^m T a ω(a) <= 2^m r <= aL/8`.
Take an equilibrium `X`, and two tubes, around the lines from `y` and from `y + 4L`. Let `X^1` be an equilibrium with an independent start, moved to the height of `X_0` at `y`, with the rings of `X` in the first tube and fresh ones elsewhere; `X^2` in the same way for the second tube. The tubes are disjoint, so the growth of `X^1` along the first line and that of `X^2` along the second one are independent, with the law of the growth of `X`. By Lemma B, used in both directions (the second time with guards for `X^i`: drawn given `X^i_0` from the joint equilibrium, with the rings of `X^i`), each is within `R` of that of `X` along the same line. And the growths of `X` along the two lines differ by two increments over the length `4L`. All this fails at most with probability
`C exp(-cR^2/L) + P( (6) fails ) + Cρ^S`.
The first is `C exp(-cra)`, the last at most `C exp(-cr)`. If two independent variables with one law differ by more than `s` with probability `P`, each is farther than `s` from its median with probability at most `2P`. So
(7) `P( |Y_w(T) - med| > r/4 ) <= C exp(-cra) + C P( (6) fails )`.

**The guards hold.** At time 0: `C exp(-cS^2/L) <= C exp(-cra)`, by (1). Along a line, for an equilibrium of slope `w'`, `|w'-u| <= 2a`: let `I` be the first number with `2^(-I)T <= c_2S`, `c_2` small. Reach a time `t <= T` by pieces of length `2^(-i)T`, `1 <= i <= I`, at most two of each, and a rest.
*The rest:* on an interval of length `c_2S` the height on the line moves by more than `S/2` with probability at most `C exp(-cS)`. There are `2^I <= CT/r + 1 <= C a^(-m-1)` such intervals, and `a^(-m-1) exp(-cS) <= C exp(-cr)`, as `1/a <= r`.
*The pieces:* at most `2^i` of length `τ = 2^(-i)T`; each has the law of `Y_(w')(τ)`. Allow it `M_i = c_η 2^(-ηi) S`, with `c_η` such that they add up to at most `S/2`. (The growths of the pieces add up only up to a constant each, as `y_t` is rounded. There are at most `C log(1/a)` pieces, and `M_i >= c a^(1/4) S`, so this is small against the `M_i`.) Let `a_i` be the smaller one of `δ` and `s_i a`, where `s_i = s 2^(2ηi)`, `s^(m+1) = c_η B/64`. For large `B` we have `s >= 2`, so `a_i >= 2a`. The claim can be used for `τ, M_i, a_i`, since
`τ a_i ω(a_i) <= 2^(-i) s_i^(m+1) T a ω(a) <= 2^(-i) 2^(i/2) s^(m+1) r <= 2^(-ηi) c_η B r/64 = M_i`.
*The gain:* if `a_i = s_i a`, then `M_i a_i = (c_η B s/64) 2^(ηi) r a`. If `a_i = δ`, then `M_i a_i = (c_η B δ/64) 2^(-ηi) r`, and `2^(2ηi) <= C a^(-1/2)`. For large `B` both are at least `64 · 2^(ηi) r a`. So all pieces together fail at most with probability
`sum over i of 2^i A exp( -64 · 2^(ηi) α r a ) <= C A exp(-64αra)`, as `αra >= Λ >= 1`.

**The mean.** So the right side of (7) is at most `P(r) = C_3 exp(-c_3ra) + C_3 A exp(-64αra)`, and the same holds with `r' >= r` in place of `r` and the same `a`, up to `c_1T`; beyond, use the large deviations, by which `|med|` is also small against `c_1T`. Integrating, `|med| <= r/4 + C/(ca) + C A exp(-64αra)/(αa) + C`. As `1/a <= αr/Λ`, this is at most `r/2` for large `Λ`. So `P(|Y_w(T)| > r) <= P(r)`, and with `αra >= Λ` and `α <= c_3/2`
`P(r) <= C_3 e^(-Λ) exp(-αra) + C_3 e^(-63Λ) A exp(-αra) <= A exp(-αra)`. ∎

*(The mean costs nothing: in equilibrium the growth is exactly linear.)*

## Proof of part 1 for straight starts

*It is enough to prove it if* `4T a ω(a) <= r`: *for* `T a ω(a) <= r` *use it with `a/4`, as `4T (a/4) ω(a/4) <= T a ω(a)`; only `α` changes.* Let `f` be straight, slope `w`, `|w-u| <= a`, `4T a ω(a) <= r < c_1T`, so `a < δ/8`; for `r >= c_1T` compare with an equilibrium over `CT` places. `L = Br/a`, `R` next to `r/4`.
*Not too low.* Let `X, W^±` be as in Lemma B, independent of `f`, `X_0(y) = f(y)`. At time 0 `f >= min(X_0 - R, W^+_0, W^-_0)` everywhere, except with probability `C exp(-cR^2/L) + C exp(-ca^2L)`, by (1). With the same rings this stays so, up to the error of Lemma A (ii), which is 0 in the middle: `f_T(y_T) >= X_T(y_T) - R`, except with probability `C exp(-cra)`, by part 1 for the slopes `w`, `w±a` and deviations `S`. And `X_T(y_T)` is within `r/2` of its mean by part 1, as `T a ω(a) <= r/2`; so `f_T(y_T)` is at most `R + r/2`, less than `r`, too low.
*Not too high.* Let `V^±` be straight, slopes `w±a`, `V^- <= f <= V^+` step by step, raised at `y` by an even number next to `aL/2`. Except with probability `C exp(-cra)`, `X_0 >= min(f - R, V^+, V^-)` everywhere. So by Lemma A (i), used twice, `X_T >= min(f_T - R, V^+_T, V^-_T) - 4k`, `k` next to `r/32`, except with probability `Cρ^(k^2)`. By the first half, for the slopes `w±a`, the tilt `2a` and the deviation `S = Br/64` (if `S >= c_1T`, by the comparison with an equilibrium), `V^±_T(y_T) > X_T(y_T) + 4k`. So the minimum is `f_T - R`, and `f_T(y_T) <= X_T(y_T) + R + 4k`, with `R + 4k` next to `3r/8` and `X_T(y_T)` again within `r/2` of its mean. ∎

## Proof of part 2

The constant `c` of part 2 is called `c_4` here. Let `X'` have the start of `X` and fresh rings farther than `L` from the line. (Take `L-3` for `L` in Lemma B.) We may assume that `αa^2L` is large; so `aL >= 1/a`. Use Lemma B with the tilt `a/2`, `S = aL/128`, `R = 0`. All slopes lie within `a/2` of `u`.
(4): `T ω(a) a/2 <= c_4 aL/2 <= (a/2)L/8`. (5) holds, since both start alike.
(6): at time 0 it fails with probability at most `C exp(-cS^2/L) = C exp(-ca^2L)`. Along the lines take the sum over pieces from above, with `M_i = c_η 2^(-ηi) S` and `a_i` the smaller one of `δ` and `2^(2ηi) a`. Part 1 can be used, as `τ a_i ω(a_i) <= 2^(-i) 2^(i/2) T a ω(a) <= 2^(-i/2) c_4 aL <= M_i` for `c_4 = c_η/128`. The gain: `M_i a_i >= c 2^(ηi) a^2 L`; in the case `a_i = δ` because `2^i <= CT/S <= C a^(-m-1)`, as before. So the pieces fail with probability at most `C exp(-cαa^2L)`, and the rests with `C a^(-m-1) exp(-caL)`, which is no more than that.
Lemma B in both directions gives `X'_T(y_T) = X_T(y_T)`. ∎

## Proof of part 3: all times at once, in equilibrium

*Let `|w-u| <= a <= δ` and `T a ω(a) <= c_η r`. Then* `P( |Y_w(t)| > r for some t <= T ) <= A' exp(-α' r a)`, *with `A', α'` that depend on the same things as `A, α`. So `|Y_w(t) - Y_w(s)| <= 2r` for all `s < t <= T` together.*
*Proof.* This is "Along a line" in the paragraph on the guards, with `r` in place of `S`. Assume that `α' r a` is large. Take the pieces `τ = 2^(-i)T` with `M_i = c_η 2^(-ηi) r` and `a_i` the smaller one of `δ` and `2^(2ηi) a`. Then `τ a_i ω(a_i) <= 2^(-i/2) T a ω(a) <= M_i`, so part 1 can be used. The gain is `M_i a_i >= c 2^(ηi) r a`; in the case `a_i = δ` because `2^i <= CT/r <= C a^(-m-1)`. The rests fail with probability at most `C a^(-m-1) exp(-cr)`, which is no more than that, as `1/a <= r`. ∎
*For all places within `ℓ` of the line as well,* add (1): the increments over `ℓ` are at most `r`, except with probability `C exp(-cr²/ℓ)` for each of the times on a grid of step `c_2 r`.
