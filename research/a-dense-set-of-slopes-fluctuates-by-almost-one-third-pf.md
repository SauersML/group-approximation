---
rg: 2
id: a-dense-set-of-slopes-fluctuates-by-almost-one-third-pf
kind: route
title: "Proof: follow the bend into pieces that carry their fair share of it; only a corner could prevent this, and the noise excludes corners on every scale"
target: a-dense-set-of-slopes-fluctuates-by-almost-one-third
requires: [the-speed-has-no-corner-at-any-rate, the-speed-has-a-hoelder-continuous-derivative, shrinking-edges-fluctuate-by-at-most-one-third, shrinking-edges-have-tails-without-loss-at-every-slope, any-update-order-obeys-the-path-formula-up-to-logs, neighbour-rules-have-diffusive-distances, blocked-jumps-beat-independent-exponential-gaps, edges-forget-their-start]
---

*17 December 2026. By an AI agent, by hand. In an earlier form each part was read line by line by other AI agents, each on their own: Steps 1 and 3 by two of them, Step 2 by two, Step 5 by one, whose own proof it follows. They found the parts correct, given the pages they quote, and asked for some sentences more; these are in. This text was put together from the parts after that. Then an AI agent without a part in it read it from the first line to the last: correct, given the pages it quotes. After that only the sentences they asked for came in. No person has checked it.*

**What we are least sure of.** The table in Step 1: that the proof quoted there uses its choice of the scale at these places only.

## What is used

`H` is a compact interval in `(-1,1)`, and `δ > 0` is so small that the slopes within `5δ` of `H` still form a compact set in `(-1,1)`. Constants called `C`, `c` depend on the rule and on `H`, and may change from line to line. All edges use the same rings. `μ_w(a) = μ([w-a,w+a])`. It is enough to take one straight edge for each slope, the one closest to its line. By order any other one differs from it by at most a constant for ever, and `1/a_T` goes to infinity; so only `T_0` depends on the distance.

* **The bend.** By `shrinking-edges-fluctuate-by-at-most-one-third`, part 3, `v` is strictly concave, so `μ` is positive on every interval. By `the-speed-has-no-corner-at-any-rate` `v'` is continuous, so `μ` has no atoms.
* **[T]**, `shrinking-edges-have-tails-without-loss-at-every-slope`, part 1 with the power 2. Let `ω` be a function on `(0,δ]` that does not decrease, with `ω >= μ_w`, `ω(ka) <= k²ω(a)` for `k >= 1`, and `ω(δ) >= 1`. If `T a ω(a) <= r`, then for equilibrium and for straight starts of slope `w` the height on the line of speed `v'(w)` moves in the time `T` by `T(v(w) - wv'(w))`, up to `r`, except with probability `A exp(-αra)`. `A` and `α` depend on neither `w` nor `ω`. One may always take for `ω(a)` the largest of `(a/δ)²` and all `k^(-2)μ_w(ka)` with `k >= 1`, `ka <= δ`.
* **Rows.** In equilibrium, and for straight starts at every time, an increment over `n` places differs from slope times `n` by more than `r` with probability at most `C exp(-cr²/n)`. In equilibrium its variance is at least `cn` for large `n` (`blocked-jumps-beat-independent-exponential-gaps`, "Seen from a place").
* **Order.** Two equilibria, or straight edges, of slopes `w < w'` can be started in order, step by step; this stays so. For every edge `g`, `g_T(x) <= g_0(y) + W^y_T(x)` for all `y`; here `W^y` starts from the wedge `|· - y|`. For `y < y'` every step of `W^y` is at least that of `W^(y')`.
* **Path formula.** Let `β = C (log T)^(3/2)`. For a given edge `g` and a given place `x` there is, except with probability `CT^(-10)`, a *winner* `y`: `g_0(y) + W^y_T(x) <= g_T(x) + β`.
* **Signs** (`edges-forget-their-start`, Step 1 of its proof). If a wedge rises more than another edge over an interval, then right of this interval each of its steps is at least that of the other edge. If it rises less, then left of the interval each of its steps is at most that of the other one.

## Step 1. No scale looks like a corner, unless there is far more bend just outside

**Lemma 1.** *For each `C_2 >= 2` there are `K_0`, `η_0 <= 1` and `c_0 > 0` such that for `w` within `δ` of `H` and small `a` the following can't all be true. Let `Δ = μ_w(a)`.*
1. `μ_w(b) <= (1+η_0)Δ` *for* `a <= b <= K_0a`;
2. `μ_w(b) <= C_2 (b/(K_0a))² Δ` *for* `K_0a <= b <= 3δ`;
3. `Δ >= a²/c_0`.

*Proof.* This is the proof of `the-speed-has-a-hoelder-continuous-derivative`, Steps 1 to 5, with `u = w`, `a_* = a`, `K = K_0` and `η = η_0`. Its Step 0 chooses `u` and `a_*` in such a way that (1), (2) and (3) there are true. After that they are used only as follows, and our conditions do the same.

| place there | what is needed | why it is true here |
|---|---|---|
| (3), so also (4), (5), (6) and Step 5 | `v'` is constant up to `ηΔ` on `[u+a, u+Ka]`, and on the left | 1 |
| Steps 1 and 2: [T] at `u+s`, where `l <= s <= K^(1/4)l` and `l = K^(1/2)a` | `μ_(u+s)(b) <= max(ηΔ, 9(b/s)²Δ)` for `b <= δ` | for `b <= s-a` by 1, as `[u+s-b, u+s+b]` lies in `[u+a, u+Ka]`; for larger `b` we have `b >= s/2` and `μ_(u+s)(b) <= μ_u(3b)`, by 1 and 2 at most `max(2, 9C_2(b/(Ka))²)Δ`, and `s <= K^(3/4)a`; so `K >= C_2²` is enough; the same at `u-s`, with left and right exchanged |
| Step 4: [T] at `u` | `μ_u(b) <= C max(1, b²L)Δ` for `b <= δ` | 1 and 2, since `L = Λ²/(Ka²)`; `K >= C_2Λ²` is enough |
| [T] asks for `ω(δ) >= 1` | `Δ/a²` is large | 3; `c_0` is chosen after `K` |
| Units: `β <= εL^(1/2)` | `T = L/Δ` is at most a power of `L` | 3: `T <= C(K)L²`; also `T >= cL`, as `Δ` is bounded, so events of probability `CT^(-10)` are rare there |

In the first row nothing else enters but that `v'` falls. The numbers `ε, B, Λ, δ', δ''` there don't depend on `C_2`; `K` is chosen after them, then `η`, then `c_0`. ∎

## Step 2. A slope at which the bend is regular on all scales

This is part 1 of the theorem. Let `m > 1` be given, and take `K_0`, `η_0`, `c_0` for `C_2 = 2`. Let `θ = η_0/8` and `σ = θ²/150000`, made a little smaller so that `1/(4σ)` is whole. Then let `ρ` be small, with `1/ρ` whole: `ρ <= σ/4`, `256K_0ρ² <= σ`, and
`m' = log(100/(θρ)) / log(1/(4ρ)) <= min(m, 3/2)`.
This is possible, as `m' = 1 + log(400/θ)/log(1/(4ρ))`.

**One step.** Let `Q` be an interval of length `l` in `H` with
(I) *each of its two end pieces of length `σl` has mass at most `(θ/100)μ(Q)`.*
Cut it into `1/ρ` equal children. For a child `Q'` let `3Q'` be `Q'` with its neighbours in `Q`. Leave out
* *thin* children, `μ(Q') < (θ/100)ρμ(Q)`; together at most `(θ/100)μ(Q)`;
* *end* children, which come closer than `σl/2` to an end of `Q`; by (I) together at most `(2θ/100)μ(Q)`;
* *overshadowed* ones, `μ(Q') < (θ/300)μ(3Q')`; together at most `(θ/100)μ(Q)`, as each place is in at most three of the `3Q'`.

So all these together have at most `(θ/25)μ(Q)`.

*Say we want bend on the left.* Let `Q'_0` be the last child, from the left, for which the part of `Q` on the left of `3Q'_0` has mass below `(θ/8)μ(Q)`. By (I) it is neither one of the first two children nor the last one. Let `P` be `Q'_0` with its left neighbour.
* **Normal step:** `μ(P) <= (1-θ)μ(Q)`. Then the children on the right of `Q'_0` have together at least `(7θ/8)μ(Q)`. So one of them is not left out. Call it `Q*`.
* **Heavy step:** `μ(P) > (1-θ)μ(Q)`. Let `Q* = P`. By (I) it is farther than `σl/2` from the ends of `Q`.

*New ends.* On each side of `Q*` take the interval `E` of length `ρl` next to it, and cut it into pieces of length `4σρl`. One of them has mass at most `4σμ(E)`. After a normal step `μ(E) <= (300/θ)μ(Q*)`, and after a heavy one `μ(E) <= 2θμ(Q*)`; so this piece has at most `(θ/100)μ(Q*)`. Let the new interval `Q_1` end at the *outer* end of this piece. Its length is between `ρl` and `4ρl`, so its own end pieces lie in the light pieces, and (I) is true again. It is at least `σl/4` away from the ends of `Q`. And
(4) `μ(Q_1) >= (θ/100)ρμ(Q)` *after a normal step,* `μ(Q_1) >= (1-θ)μ(Q)` *after a heavy one;*
(5) *after a normal step at least `(θ/8)μ(Q)` lies in `Q` on the left of `Q_1`.*

**All steps.** Start in any given interval in `H`. As `μ` has no atoms, for a fine cut the first and the last child together have less than half of the mass; so another child is not overshadowed, and new ends as above give `Q_0` with (I). Then go on, and **change the wanted side after each normal step.** Let `l_n = |Q_n|`, `M_n = μ(Q_n)`, and let `u` be the common place of all `Q_n`. Then
(6) `ρl_n <= l_(n+1) <= 4ρl_n`, *and* `[u-σl_n/4, u+σl_n/4] ⊂ Q_n ⊂ [u-l_n, u+l_n]`.

**(R1).** Let `a <= b <= σl_0/4`. Let `n` be the largest number with `b <= σl_n/4`, and `k` the smallest one with `l_k <= a`. Then `k > n`, `μ_u(b) <= M_n`, and `μ_u(a) >= M_k >= (θρ/100)^(k-n)M_n` by (4). From `a < l_(k-1) <= (4ρ)^(k-1-n)l_n` and `l_n < 4b/(σρ)` one gets `(4ρ)^(-(k-n)) < b/(σρ²a)`. Hence
`μ_u(b)/μ_u(a) <= (100/(θρ))^(k-n) <= (b/(σρ²a))^(m')`.
In the same way, for `σl_n/4 <= b <= σl_0/4`,
(7) `μ_u(b) <= (4b/(σρl_n))^(m') M_n`.

**There are never three heavy steps in a row,** once `l_n` is small. Suppose that the steps from `Q_n` to `Q_(n+3)` are heavy. Let `a = l_(n+3) <= (4ρ)³l_n` and `Δ = μ_u(a) >= M_(n+3) >= (1-θ)³M_n`, so `M_n <= (1+η_0)Δ`. All three conditions of Lemma 1 hold with `C_2 = 2`:
* *1:* `K_0a <= σρl_n/4`, and for `b <= σl_n/4` we have `μ_u(b) <= M_n`.
* *2:* For `b <= σl_n/4` this is clear. For `b` up to `σl_0/4` use (7) with `m' <= 3/2`; the bracket there is at least 1 and at most `b/(K_0a)`. For larger `b` `μ_u(b)` is at most a constant, and `(b/(K_0a))²Δ >= c_u a^(-1/2)` by 3 below, which is large.
* *3:* By (R1) `Δ >= c_u a^(3/2)`, where `c_u > 0` depends on the start. For small `a` this is more than `a²/c_0`.

That is impossible. *(No circle: `θ` depends on `η_0` only, and `ρ` comes after `θ` and `K_0`. Neither (R1) nor (7) uses this paragraph.)*

**(R2), (R3).** So among three steps in a row one is normal, and among six in a row there are normal steps for both sides. Let `a` be small, and `n` the largest number with `a <= σl_n/4`; so `μ_u(a) <= M_n` and `l_n < 4a/(σρ)`. By (5), for the steps from `Q_(n-6)` to `Q_n`, on each side of `u` there is mass at least `(θ/8)M_n` within `ρ^(-6)l_n`. This is (R3). A normal step has `M_(j+1) <= (1-θ/8)M_j`, again by (5). So `M_(n-3k) >= 2M_n` for a fixed `k`, and this is (R2). ∎

**In the form in which it is used.** Let `u` be such a slope, with `m < 2`. From now on `C`, `c` may depend on `m`, too. "Small" and "large `T`" may depend on `u`, and `c_u > 0` does. For `0 < a <= b <= a_u`
(R) `μ_u(b) <= C(b/a)^m μ_u(a)`, `μ_u(a) <= C(a/b)^γ μ_u(b)` with `γ = log 2/log λ`, *and* `μ([u-a,u])`, `μ([u,u+a]) >= cμ_u(a)`.
The second is (R2), repeated; the third is (R3) for `a/λ`, with (R1). By the first `μ_u(a) >= c_u a^m`, which is much more than `a²`.

## Step 3. No corner near `u` either, as seen from `u`

**Lemma 2.** *For each `η > 0` there is `κ > 0` with* `μ_w(κs) <= ημ_u(s)` *for all small `s` and all `w` with `|w-u| <= 2s`.*

*Proof.* Suppose `μ_w(κs) > ημ_u(s)`. We have `μ_w(s) <= μ_u(3s) <= C_3μ_u(s)`. Take `K_0`, `η_0`, `c_0` of Lemma 1 for a large number `C_2` that depends on `η`, let `(1+η_0)^N > C_3/η` and `κ = K_0^(-N-1)`. Among the `N+1` steps from `κs` to `s`, each by the factor `K_0`, there is one from `a` to `K_0a` with `μ_w(K_0a) <= (1+η_0)μ_w(a)`. Let `Δ = μ_w(a) >= ημ_u(s)`. So 1 of Lemma 1 is true. *2:* For `K_0a <= b <= s` `μ_w(b) <= C_3μ_u(s) <= (C_3/η)Δ`. For `s <= b <= a_u/3` `μ_w(b) <= μ_u(3b) <= C(b/s)²μ_u(s) <= (C/η)(b/(K_0a))²Δ`, as `K_0a <= s`. For larger `b` the right side of 2 is at least `c_u s^(m-2)`, which is large. *3:* `Δ >= ηc_u s^m`, much more than `a²`. By Lemma 1 this is impossible. ∎

**Lemma 3.** *For each `ε > 0` there is `κ > 0` such that for large `T`, small `s`, `|w-u| <= 2s` and `r = εκTsμ_u(s)`: a straight edge that starts within a fixed distance of the line `wx` is at the place `x` and the time `T` within `r + C` of `wx + Tv(w)`, except with probability `A exp(-ακsr)`.*

*Proof.* Use [T] with the tilt `κs` and the function `ω` named there. The condition `Tκsω(κs) <= r` asks for `ω(κs) <= εμ_u(s)`. For `k <= κ^(-1/2)`: `μ_w(kκs) <= μ_w(κ^(1/2)s) <= εμ_u(s)` for small `κ`, by Lemma 2. For `κ^(-1/2) <= k <= 1/κ`: `k^(-2)μ_w(kκs) <= κμ_u(3s) <= Cκμ_u(s)`. For `k >= 1/κ`, as long as `kκs <= a_u/3`: at most `k^(-2)μ_u(3kκs) <= Cκ²μ_u(s)`. For larger `k`: at most `C_us²`; this and `(κs/δ)²` are small against `μ_u(s) >= c_us^m`. ∎

**The own scale.** For large `T` let `a_T` be the solution of `Ta²μ_u(a) = 1`; the left side is continuous and increasing. By (R)
(8) `c_uT^(1/(2+m)) <= 1/a_T <= C_uT^(1/(2+γ))`, *and* `Ts²μ_u(s) >= c(s/a_T)²` *for* `a_T <= s <= a_u`.

**Lemma 4 (where the winners are).** *Let `ε`, `κ` be as in Lemma 3, `s = Ma_T` with a fixed `M >= 1`, `|w-u| <= s`, and let `x` be a place. For large `T` every winner `y` at `x` for a straight edge of slope `w` satisfies*
`|y - x - Tv'(w)| <= 5εTμ_u(s)`,
*except with probability `C_ε exp(-c_εM²) + CT^(-10)`.*

*Proof.* Let `r = εκTsμ_u(s)`. By (8) `sr >= cεκM²`, and `r >= cεκ/a_T` is larger than `β` and all constants. Lemma 3 is used for the slopes `w` and `w ± κs`. The wedge with tip `y` lies above the straight edge of slope `w-κs` through `(y,0)`, up to a constant; edges of this slope through different `y` differ by constants, up to a bounded error, for ever, so one exceptional event is enough for all `y`. If `y` is a winner,
`wy + (w-κs)(x-y) + Tv(w-κs) - r - C <= wx + Tv(w) + r + C + β`.
So `κs(y-x) <= T(v(w)-v(w-κs)) + 4r <= Tκs(v'(w)+μ_w(κs)) + 4r`, and `μ_w(κs) <= εμ_u(s)` (this was used in Lemma 3). Divide by `κs`. The other side in the same way, with `w+κs`. ∎

## Step 4. The height, from above

At `u` the function `ω` of [T] is at most `Cμ_u(a)` for small `a`: by (R) with `m <= 2` for `ka <= a_u`, and the other terms are at most `C_ua²`. So `Ta_Tω(a_T) <= C/a_T`, and [T] with the tilt `a_T` allows every `r = x/a_T` with `x >= C`: `H_T` is farther than `r` from `T(v(u) - uv'(u))` with probability at most `A exp(-αx)`. This is the second bound in part 2 of the theorem. ∎

## Step 5. The height, from below

This is the proof of `at-curved-slopes-heights-fluctuate-by-one-third-exactly`, part 2, with other slopes. There they stand at equal distances, and a second derivative puts bend between them. Here their distances from `u` grow by a factor, and (R) does it.

Let `f` be a straight edge or the equilibrium of slope `u`. Choose in this order: `Λ`, large; `ε`, small, and with it `κ`; `K`, large; `η <= 1/K`, small; `T`, large. Let
`D_2 = Ka_T`, `D_3 = ΛD_2`, `D = ΛD_3`, `ℓ = a_T^(-2)/K`, `L = ηa_T^(-2)`, *so* `L <= ℓ`.
Let `e_2`, `e_3` be straight edges of slopes `u+D_2`, `u+D_3`, and `e_- <= e_* <= e_+` equilibria of slopes `u-D`, `u`, `u+D`, in order step by step, independent of `f_0` and of the rings. *With high probability* means: except with a probability at most `p(K)` for `T >= T_0(K,η)`, where `p(K)` goes to 0 for `K -> ∞` and depends on `Λ` and `ε`, too.

**Lemma 5.** *With high probability, at time `T`,* `step of e_- <= step of f <= step of e_+` *at all places in `[z,z+L)`.*

*Proof of the right half;* the left one is proved in the same way, for the same rule, with left and right exchanged in the argument; by (R) there is bend on both sides.
*Bend between the slopes.* By (R) `v'(u+D_2) - v'(u+D_3) >= cμ_u(D_3) - μ_u(D_2) >= (c - CΛ^(-γ))μ_u(D_3) >= c_1μ_u(D_3)` for large `Λ`.
*Two winners in order.* Let `Y_2` be a winner for `e_2` at `z-ℓ`, and `Y_3` one for `e_3` at `z+L+ℓ`. By Lemma 4, for both with `s = D_3`, so `M = ΛK`, with high probability
`Y_2 - Y_3 >= c_1Tμ_u(D_3) - 10εTμ_u(D_3) - 2ℓ - L`.
For small `ε` this is at least `(c_1/2)Tμ_u(D_3) - 3ℓ`, and `Tμ_u(D_3) >= c(ΛK)^γ a_T^(-2)` is larger than any fixed multiple of `ℓ` for large `K`. So `Y_3 < Y_2`, and each step of `W^(Y_3)` is at least that of `W^(Y_2)`.
*Left of the window,* over `[z-ℓ,z]`. Write `Δ` for increments over this interval at time `T`. With high probability those of `e_2` and `f` are their slope times `ℓ` up to `K^(1/4)ℓ^(1/2) = K^(-1/4)/a_T`, and `D_2ℓ = 1/a_T`. As `Y_2` is a winner at the left end,
`ΔW^(Y_2) - Δf >= Δe_2 - β - Δf >= (1 - 2K^(-1/4))/a_T - β - C > 0`.
By the statement on signs each step of `W^(Y_2)` right of `z` is at least that of `f`.
*Right of the window,* over `[z+L,z+L+ℓ]`, in the same way `ΔW^(Y_3) <= Δe_3 + β < Δe_+`, as `(D-D_3)ℓ = Λ(Λ-1)/a_T`. So each step of `W^(Y_3)` left of `z+L` is at most that of `e_+`.
On the window: `f <= W^(Y_2) <= W^(Y_3) <= e_+`, step by step. ∎

**From rough rows to rough heights.** Let `X`, `X_-`, `X_*`, `X_+` be the increments of `f`, `e_-`, `e_*`, `e_+` over `[z,z+L]` at time `T`.
*The equilibrium is rough.* `Var X_* >= cL`, and its fourth moment around the mean is at most `CL²`. So by Paley and Zygmund there are `c_2, c_3 > 0`, which don't depend on `K`, `η`, `T`, with `P(|X_* - k| >= c_2L^(1/2)) >= c_3` for every number `k`.
*The edge is close to it.* With high probability `X` and `X_*` both lie between `X_-` and `X_+`. And `X_+ - X_- >= 0` has the mean `2DL = 2Λ²Kη/a_T`, while `L^(1/2) = η^(1/2)/a_T`. So
`P(|X - X_*| >= c_2L^(1/2)/4) <= p(K) + 8Λ²Kη^(1/2)/c_2`.
Take first `K` and then `η` so that this is at most `c_3/2`.
*The heights.* Let `X^0` be the increment of `f_0` over `[z,z+L]`, moved by `[Tv'(u)]` places. `X_*` is independent of it. So `|X - X^0| >= (3/4)c_2L^(1/2)` with probability at least `c_3/2`. But `X - X^0 = H_T(z+L) - H_T(z)`, and these two have the same law, up to a constant and a bounded error. If `|H_T - k| < (3/8)c_2L^(1/2) - C` had a probability above `1 - c_3/4` for some number `k`, then `|X - X^0| < (3/4)c_2L^(1/2)` would have one above `1 - c_3/2`. So
`P(|H_T - k| >= cL^(1/2)) >= c_3/4` *for every number `k`,*
and `L^(1/2) = η^(1/2)/a_T`. This is the first bound in part 2. ∎

## Step 6. The corollary

Let `0 < ε < 1` and `m = 1+ε`. For a slope of part 1 with this `m`, by part 2 and (8), `Var H_T >= c_uT^(2/(2+m))`, and `2/(3+ε) > 2/3 - ε`. So it is at least `T^(2/3-ε)` for large `T`. Such slopes are dense in every `H`. For `ε >= 1` take the slopes for `ε = 1/2`. ∎

## Is there a circle?

No. [T], the path formula and the bounds for rows hold at every slope, whatever the bend is. Step 1 uses them and the chosen scale only. Step 2 is about measures; of the noise it uses Lemma 1. Steps 3 to 5 use (R) at the one slope `u`.
