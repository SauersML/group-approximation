---
rg: 2
id: a-dense-set-of-slopes-fluctuates-by-at-least-one-third-pf
kind: route
title: "Proof: go again and again to the densest piece of the bend; there it is regular from above by the choice and from below by the noise, and then it says how large the fluctuations are"
target: a-dense-set-of-slopes-fluctuates-by-at-least-one-third
requires: [the-speed-has-no-corner-at-any-rate, the-speed-has-a-hoelder-continuous-derivative, shrinking-edges-fluctuate-by-at-most-one-third, shrinking-edges-have-tails-without-loss-at-every-slope, any-update-order-obeys-the-path-formula-up-to-logs, neighbour-rules-have-diffusive-distances, blocked-jumps-beat-independent-exponential-gaps, edges-forget-their-start, at-curved-slopes-heights-fluctuate-by-one-third-exactly]
---

*18 December 2026. By an AI agent, by hand. Two AI agents without a part in the work read it from the first line to the last, each on their own: correct, given the pages it quotes. One of them had read an older version with a loss before. After that only the wordings they asked for and Corollaries 2 and 3 came in. One of the two has read Corollary 3 and its proof as well: correct. Steps 1, 3 and 4 and most of Step 5 had been read before by other AI agents in an earlier form: correct. No person has checked it.*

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

**Lemma 1.** *For each `C_2 >= 2` there are `K_0`, `η_0 <= 1` and `c_0 > 0` such that for `w` within `δ` of `H` and small `a` the following can't all be true. Let `Δ = μ_w(a)`. (`K_0`, `η_0`, `c_0`, and how small `a` has to be, depend on `C_2`, the rule and `H` only, not on `w`.)*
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

## Step 2. The densest piece

This is part 1 of the theorem. The *density* of an interval `I` is `μ(I)/|I|`. Let an interval in `H` be given.

*If `v''(u)` exists and is not 0 for some `u` in it,* take this `u`: `μ_u(a)/a` has a positive limit, and (R1), (R2) are clear, with any `λ > 2`. *Otherwise* `v''` is 0 at almost every slope of the interval, since `v'` is monotone. Let `J_0 = [p,q]` be a piece of it with `v''(p) = v''(q) = 0`, and `X_0` its density; it is positive. So there is `t_0 > 0` such that a piece of length `t <= t_0` next to `J_0` has mass at most `X_0t`.

**The choice.** Given `J_n`, of length `L_n`, look at all intervals `I ⊂ J_n` with `|I| >= L_n/4`. There is one with the largest density, as `μ` has no atoms. If it is not shorter than `L_n/2`, one of its halves has the largest density, too. So there is one of length between `L_n/4` and `L_n/2`. Call it `J_(n+1)`, and its density `X_(n+1)`. Then `X_(n+1) >= X_n`, as `J_n` was a candidate. Let `u` be the common place of all `J_n`.

**What lies next to it is not denser.** *A piece `E` next to `J_n`, of any length `t <= t_0`, has* `μ(E) <= X_nt`. For `n = 0` this was said. Let `E` first be in `J_(n-1)`. Then `J_n ∪ E` was a candidate, so `μ(J_n) + μ(E) <= X_n(L_n + t)`, and `μ(J_n) = X_nL_n`. If `E` goes beyond `J_(n-1)`, the rest of it lies next to `J_(n-1)`, and by induction its density is at most `X_(n-1) <= X_n`.

**(R1).** Let `a <= b` be smaller than `L_0` and `t_0`, `L_k <= a < L_(k-1)` and `L_n <= b < L_(n-1)`; so `n <= k`. The interval `[u-b,u+b]` consists of `J_n` and at most two pieces next to it. So `μ_u(b) <= 2bX_n`. And `μ_u(a) >= μ(J_k) = X_kL_k >= X_ka/4 >= X_na/4`. Hence `μ_u(b)/b <= 8μ_u(a)/a`. And `X_k >= X_0`, so `μ_u(a) >= X_0a/4`.

**(R2).** Take `K_0`, `η_0`, `c_0` of Lemma 1 for `C_2 = 16`. *For small `a`* `μ_u(K_0a) > (1+η_0)μ_u(a)`. Otherwise all three conditions of Lemma 1 would hold for `w = u`:
* *1* is clear.
* *2:* By (R1) `μ_u(b) <= 8(b/(K_0a))(1+η_0)Δ <= 16(b/(K_0a))²Δ` for `K_0a <= b <= a_u`. For larger `b` `μ_u(b)` is at most a constant, and `(b/(K_0a))²Δ` is at least `c_u/a`.
* *3:* `Δ >= c_ua`, much more than `a²`.

Use this again and again until the factors `1+η_0` give 2. ∎

**In the form in which it is used.** "Small" and "large `T`" may depend on `u`, and `c_u > 0` does. For `0 < a <= b <= a_u`
(R) `μ_u(b) <= 8(b/a)μ_u(a)`, `μ_u(a) <= C(a/b)^γ μ_u(b)` with `γ = log 2/log λ`, *and* `μ_u(a) >= c_ua`.

## Step 3. No corner near `u` either, as seen from `u`

In Lemmas 2 and 3 `κ` depends on `η` or `ε`, on the rule and on `H` only. How small `s` and how large `T` have to be may depend on `u`, too.

**Lemma 2.** *For each `η > 0` there is `κ > 0` with* `μ_w(κs) <= ημ_u(s)` *for all small `s` and all `w` with `|w-u| <= 2s`.*

*Proof.* Suppose `μ_w(κs) > ημ_u(s)`. We have `μ_w(s) <= μ_u(3s) <= C_3μ_u(s)`. Take `K_0`, `η_0`, `c_0` of Lemma 1 for a large number `C_2` that depends on `η`, let `(1+η_0)^N > C_3/η` and `κ = K_0^(-N-1)`. Among the `N+1` steps from `κs` to `s`, each by the factor `K_0`, there is one from `a` to `K_0a` with `μ_w(K_0a) <= (1+η_0)μ_w(a)`. Let `Δ = μ_w(a) >= ημ_u(s)`. So 1 of Lemma 1 is true. *2:* For `K_0a <= b <= s` `μ_w(b) <= C_3μ_u(s) <= (C_3/η)Δ`. For `s <= b <= a_u/3` `μ_w(b) <= μ_u(3b) <= C(b/s)μ_u(s) <= (C/η)(b/(K_0a))²Δ`, as `K_0a <= s`. For larger `b` the right side of 2 is at least `c_u/s`, which is large. *3:* `Δ >= ηc_us`, much more than `a²`. By Lemma 1 this is impossible. ∎

**Lemma 3.** *For each `ε > 0` there is `κ > 0` such that for large `T`, small `s`, `|w-u| <= 2s` and `r = εκTsμ_u(s)`: a straight edge that starts within a fixed distance of the line `wx` is at the place `x` and the time `T` within `r + C` of `wx + Tv(w)`, except with probability `A exp(-ακsr)`.*

*Proof.* Use [T] with the tilt `κs` and the function `ω` named there. The condition `Tκsω(κs) <= r` asks for `ω(κs) <= εμ_u(s)`. For `k <= κ^(-1/2)`: `μ_w(kκs) <= μ_w(κ^(1/2)s) <= εμ_u(s)` for small `κ`, by Lemma 2. For `κ^(-1/2) <= k <= 1/κ`: `k^(-2)μ_w(kκs) <= κμ_u(3s) <= Cκμ_u(s)`. For `k >= 1/κ`, as long as `kκs <= a_u/3`: at most `k^(-2)μ_u(3kκs) <= Cκ²μ_u(s)`. For larger `k`: at most `C_us²`; this and `(κs/δ)²` are small against `μ_u(s) >= c_us`. ∎

**The own scale.** For large `T` let `a_T` be the solution of `Ta²μ_u(a) = 1`; the left side is continuous and increasing. By (R)
(8) `c_uT^(1/3) <= 1/a_T <= C_uT^(1/(2+γ))`, *and* `Ts²μ_u(s) >= c(s/a_T)²` *for* `a_T <= s <= a_u`.

**Lemma 4 (where the winners are).** *Let `ε`, `κ` be as in Lemma 3, `s = Ma_T` with a fixed `M >= 1`, `|w-u| <= s`, and let `x` be a place. For large `T` every winner `y` at `x` for a straight edge of slope `w` satisfies*
`|y - x - Tv'(w)| <= 5εTμ_u(s)`,
*except with probability `C_ε exp(-c_εM²) + CT^(-10)`.*

*Proof.* Let `r = εκTsμ_u(s)`. By (8) `sr >= cεκM²`, and `r >= cεκ/a_T` is larger than `β` and all constants. Lemma 3 is used for the slopes `w` and `w ± κs`. The wedge with tip `y` lies above the straight edge of slope `w-κs` through `(y,0)`, up to a constant; edges of this slope through different `y` differ by constants, up to a bounded error, for ever, so one exceptional event is enough for all `y`. If `y` is a winner,
`wy + (w-κs)(x-y) + Tv(w-κs) - r - C <= wx + Tv(w) + r + C + β`.
So `κs(y-x) <= T(v(w)-v(w-κs)) + 4r <= Tκs(v'(w)+μ_w(κs)) + 4r`, and `μ_w(κs) <= εμ_u(s)` (this was used in Lemma 3). Divide by `κs`. The other side in the same way, with `w+κs`. ∎

## Step 4. The height, from above

At `u` the function `ω` of [T] is at most `Cμ_u(a)` for small `a`: by (R) for `ka <= a_u`, and the other terms are at most `C_ua²`. So `Ta_Tω(a_T) <= C/a_T`, and [T] with the tilt `a_T` allows every `r = x/a_T` with `x >= C`: `H_T` is farther than `r` from `T(v(u) - uv'(u))` with probability at most `A exp(-αx)`. This is the second bound in part 2 of the theorem. ∎

## Step 5. The height, from below

This follows the proof of `at-curved-slopes-heights-fluctuate-by-one-third-exactly`, part 2. There the edge is put between two equilibria, and that needs bend on both sides of `u`. Here one side is enough, as in `the-bend-of-the-speed-decides-the-exponent`: if one row lies above another one and the means are nearly the same, the rows are nearly the same.

Let `f` be a straight edge or the equilibrium of slope `u`. Choose in this order: `Λ`, large; `ε`, small, and with it `κ`; `K`, large; `η <= 1/K`, small; `T`, large. Let
`D_2 = Ka_T`, `D_3 = ΛD_2`, `D = ΛD_3`, `ℓ = a_T^(-2)/K`, `L = ηa_T^(-2)`, *so* `L <= ℓ`.
At least half of `μ_u(D_3)` lies on one side of `u`. Let it be the right one; for the left one the argument is the same with left and right exchanged. *(The side may change with `T`.)* Let `e_2`, `e_3` be straight edges of slopes `u+D_2`, `u+D_3`, and `e_* <= e_+` equilibria of slopes `u`, `u+D`, in order step by step, independent of `f_0` and of the rings. *With high probability* means: except with a probability at most `p(K)` for `T >= T_0(K,η)`, where `p(K)` goes to 0 for `K -> ∞` and depends on `Λ` and `ε`, too.

**Lemma 5.** *With high probability, at time `T`,* `step of f <= step of e_+` *at all places in `[z,z+L)`.*

*Proof.* *Bend between the slopes.* By (R) `v'(u+D_2) - v'(u+D_3) >= μ_u(D_3)/2 - μ_u(D_2) >= (1/2 - CΛ^(-γ))μ_u(D_3) >= c_1μ_u(D_3)` with `c_1 = 1/4`, for large `Λ`.
*Two winners in order.* Let `Y_2` be a winner for `e_2` at `z-ℓ`, and `Y_3` one for `e_3` at `z+L+ℓ`. By Lemma 4, for both with `s = D_3`, so `M = ΛK`, with high probability
`Y_2 - Y_3 >= c_1Tμ_u(D_3) - 10εTμ_u(D_3) - 2ℓ - L`.
For small `ε` this is at least `(c_1/2)Tμ_u(D_3) - 3ℓ`, and `Tμ_u(D_3) >= c(ΛK)^γ a_T^(-2)` is larger than any fixed multiple of `ℓ` for large `K`. So `Y_3 < Y_2`, and each step of `W^(Y_3)` is at least that of `W^(Y_2)`.
*Left of the window,* over `[z-ℓ,z]`. Write `Δ` for increments over this interval at time `T`. With high probability those of `e_2` and `f` are their slope times `ℓ` up to `K^(1/4)ℓ^(1/2) = K^(-1/4)/a_T`, and `D_2ℓ = 1/a_T`. As `Y_2` is a winner at the left end,
`ΔW^(Y_2) - Δf >= Δe_2 - β - Δf >= (1 - 2K^(-1/4))/a_T - β - C > 0`.
By the statement on signs each step of `W^(Y_2)` right of `z` is at least that of `f`.
*Right of the window,* over `[z+L,z+L+ℓ]`, in the same way `ΔW^(Y_3) <= Δe_3 + β < Δe_+`, as `(D-D_3)ℓ = Λ(Λ-1)/a_T`. So each step of `W^(Y_3)` left of `z+L` is at most that of `e_+`.
On the window: `f <= W^(Y_2) <= W^(Y_3) <= e_+`, step by step. ∎

**From rough rows to rough heights.** Let `X`, `X_*`, `X_+` be the increments of `f`, `e_*`, `e_+` over `[z,z+L]` at time `T`.
*The equilibrium is rough.* `Var X_* >= cL`, and its fourth moment around the mean is at most `CL²`. So by Paley and Zygmund there are `c_2, c_3 > 0`, which don't depend on `K`, `η`, `T`, with `P(|X_* - k| >= c_2L^(1/2)) >= c_3` for every number `k`.
*The edge is close to it.* The means of `X`, `X_*`, `X_+` are `uL`, `uL`, `(u+D)L`, up to a constant; for a straight edge since a shift changes it by a straight line, up to a constant. And `DL = Λ²Kη/a_T = Λ²Kη^(1/2)L^(1/2)`. Let this be at most `L^(1/2)`. Then `E(X_+-X)² <= CL`. As `X <= X_+` with high probability,
`E|X_+ - X| <= E(X_+ - X) + 2E[|X_+ - X|; X > X_+] <= DL + C + Cp(K)^(1/2)L^(1/2)`.
And `X_* <= X_+` always, so `E|X_+ - X_*| = DL`. Together
`P(|X - X_*| >= c_2L^(1/2)/4) <= C(Λ²Kη^(1/2) + p(K)^(1/2) + L^(-1/2))`.
Take first `K`, then `η`, then `T_0` so that this is at most `c_3/2`.
*The heights.* Let `X^0` be the increment of `f_0` over `[z,z+L]`, moved by `[Tv'(u)]` places. `X_*` is independent of it. So `|X - X^0| >= (3/4)c_2L^(1/2)` with probability at least `c_3/2`. But `X - X^0 = H_T(z+L) - H_T(z)`, and these two have the same law, up to a constant and a bounded error. If `|H_T - k| < (3/8)c_2L^(1/2) - C` had a probability above `1 - c_3/4` for some number `k`, then `|X - X^0| < (3/4)c_2L^(1/2)` would have one above `1 - c_3/2`. So
`P(|H_T - k| >= cL^(1/2)) >= c_3/4` *for every number `k`,*
and `L^(1/2) = η^(1/2)/a_T`. This is the first bound in part 2. ∎

## Step 6. The three corollaries

*The size.* By part 2 and (8) `Var H_T >= ca_T^(-2) >= c_uT^(2/3)` for all large `T`. This is Corollary 1.

*Corollary 2.* It is enough to look at compact intervals `I`. Suppose that `v''` exists and is not 0 only on a set of length 0 in the interval `I ⊂ H`. Then the monotone function `v'` has the derivative 0 at almost every slope of `I`. So `μ` is singular there, and at `μ`-almost every slope its density goes to infinity. Let `X > 0` be given. There is an interval in `I` with a density above `X`; move its ends a little, to slopes where `v''` is 0. Take this interval as `J_0` in Step 2, and go the second way there in any case; it only needs that `v''` is 0 at both ends of `J_0`. It gives a slope `u` in `I` with `μ_u(a) >= Xa/4` for all small `a`, so `a_T <= (XT/4)^(-1/3)`, and by part 2 `Var H_T >= c(X/4)^(2/3)T^(2/3)` for all large `T`. Here `c` depends on the rule and on `H` only, and `X` was arbitrary. So no number `C` bounds the lower limit of `Var H_T/T^(2/3)` at every slope of `I`. ∎

*Corollary 3.* Suppose that the first case is false. Then there is an interval `I` in which no slope has both bounds. If `v''(u)` exists and is not 0, then (R1) and (R2) hold at `u`, as said in Step 2, and `a_TT^(1/3)` lies between two positive numbers; so `u` has both bounds by part 2. Hence `v''` is 0 at almost every slope of `I`.
*There the variance is small.* Let `v''(u) = 0` and `η > 0`. For small `a` `μ_u(a) <= ηa`. So the function `ω` named in [T] has `ω(a) <= ηa` for small `a`, too: `k^(-2)μ_u(ka) <= ηa/k` as long as `ka` is small, and the other terms are at most `C_(u,η)a²`. Take the tilt `a = (ηT)^(-1/3)`. Then `Taω(a) <= 1/a`, so [T] allows every `r >= 1/a`, and `Var H_T <= C/a² = C(ηT)^(2/3)` for large `T`. Here `C` doesn't depend on `η`, and `η` was arbitrary.
*At a dense set of slopes it is large.* Let any interval in `I` be given. Step 2 goes the second way there and gives a slope `u` in it with (R1) and (R2). The densities `X_n` don't fall; let `X` be their limit. By the proof of (R1) `X_ka/4 <= μ_u(a) <= 2Xa` for small `a`, where `k` goes to infinity for `a -> 0`. If `X` were finite, `a_TT^(1/3)` would lie between two positive numbers, and `u` would have both bounds by part 2. No slope of `I` has. So `X = ∞`. Then `μ_u(a)/a -> ∞`, so `a_TT^(1/3) -> 0`, and by part 2 `Var H_T/T^(2/3) >= c(a_TT^(1/3))^(-2) -> ∞`. ∎

## Is there a circle?

No. [T], the path formula and the bounds for rows hold at every slope, whatever the bend is. Step 1 uses them and the chosen scale only. Step 2 is about measures; of the noise it uses Lemma 1, and only for (R2). Steps 3 to 5 use (R) at the one slope `u`.
