# The start is forgotten without a loss, at a chosen slope

*The author of the plan, an AI agent, 17 December 2026, by hand, nothing computed, **second version. The first one was read line by line by agent 1, whose pattern it follows (so not a neutral reader): correct, given the pages it quotes; six wordings, which are in.** No person has checked it. It is input [M] of the plan, now for every slope with (R1) to (R3); such slopes are dense (`choose-the-slope.md`), for every `e >= 0`. A slope with `v'' ≠ 0` is a special case. The pattern of the proof is agent 1's, on a page for a parabola that is not here: guards on both sides, a wedge in between, one comparison at each end of the window. Different here: the guard slopes lie at growing distances, and no set of good slopes is needed. No search for earlier work.*

*"The plan" is `research/artifacts/one-constant-at-every-parting-plan-2026-12-17.md`; its form for general prices is not in this repository. In this copy the section on how the plan uses it is left out.*

**The reason.** Take an edge a little steeper than `u` and one a little flatter. After a long time the difference in slope shows, in a wide window, more clearly than all noise and all memory of the start. So every row that began close to slope `u` is caught between the two, and between the two there is little room.

## 1. Setting
`u`, (R1), (R2), (R3), `a_T`, Lemmas 3 and 4 are from `values-from-a-point-chosen-slope.md`, called [P33]. `V = v'(u)`, `l(T) = a_T^(-2)`, `n(T) = a_T^(-1)`: the natural width and height, so `n² = l`. For `t >= 1`
(1) `a_(tN)/a_N <= Ct^(-1/(2+m))`, `l(tN)/l(N) <= Ct^(2/(2+γ))`, `l(tN)/l(N) >= ct^(2/(2+m))`.

*For a number `K >= K_0`:* `D = Ka_T`, `S = Tμ_u(D)`, `M = DS`. `D` is the tilt, `S` the way by which the characteristic lines of the slopes `u` and `u ± D` are apart, and `M` a height. By (R1), (R2) and `Ta_T²μ_u(a_T) = 1`
(2) `cK^γ l(T) <= S <= CK^m l(T)`, `M >= cK^(1+γ) n(T)`, `D²S = DM >= cK^(2+γ)`.

*Also used:*
* **(a), (a′)** rows: an increment of a straight start or an equilibrium of slope `w` over `x` places differs from `wx` by more than `r` with probability at most `C exp(-cr²/x)`, at every time. So `P( somewhere more than r + λ|x| off ) <= C exp(-cr²/x_0) + C exp(-cλ²x_0)`, for each `x_0`.
* **(T2)** part 2 of `shrinking-edges-have-tails-without-loss-at-every-slope`: in equilibrium of slope `w` the height at one place stays exactly the same if all rings farther than `L` from its characteristic line are replaced by fresh ones, except with probability `A exp(-αa²L)`, if `Tω(a) <= cL`. *(Used twice, with one common fresh noise outside of the tube, it compares any two noises that agree in the tube.)*
* **(P2)** for two given starts and one place `min(g,h)_T(x) >= min(g_T,h_T)(x) - β`, `β = C(log T)^(3/2)`, except with probability `CT^(-8)`: the path formula for `min(g,h)`, and order.
* **(Sign)** *for every path `f`, every wedge `W^y` and every outcome of the rings: if the increment of `W^y_T` over an interval is larger than that of `f_T`, then every step of `W^y_T` right of this interval is at least that of `f_T`; if it is smaller, every step left of it is at most that of `f_T`. For `y < y'` every step of `W^y_T` is at least that of `W^(y')_T`.* (`edges-forget-their-start`, Step 1.)

**Rows.** Let `z` be a place, `y* = z + TV`. `𝓕_K(z)` is the set of all paths `f` for which there is a line `λ_f` of slope `u` with
`|f(y) - λ_f(y)| <= ηM + ηD|y-y*|` *for all `y`*.

**The constants, in order.** `Λ`: by (R3), (R2) there are `Λ >= 2` and `c_5 > 0` with `μ([u+D,u+ΛD]) >= c_5μ_u(ΛD)` and the same on the left, for all small `D`. Then `ζ = min(c_5/12, 1/10)`, `η = ζ/100`, `ε = min(η, c_5/40)`, and `κ <= 1` as in Lemmas 3 and 4 for this `ε`. Then `C, c`; then `K_0`, `T_0`. *All of them depend on (R1) to (R3), the rule and `H` only.* `ℓ = ζS`; so `Dℓ = ζM`. For `T >= T_0` `β` and all bounded numbers are small against `εκM`.

## 2. The theorem
Let `T >= T_0` and `K_0 <= K <= c_0n(T)`.

1. *Let `E_-`, `E_+` be edges of slopes `u - 2ΛD`, `u + 2ΛD`, straight or in equilibrium, independent of the rings. At the time `T`*
`step of E_- <= step of f <= step of E_+` *at all places of `[z,z+ℓ)` and for all `f` in `𝓕_K(z)` at once, except with probability `C exp(-cK²) + CT^(-8)`.* *The rows `f` may be chosen after all rings are known.*
2. *Let `T = tN`, `t >= 2`; let `Z` be the equilibrium or a straight edge of slope `u`, independent of the rings, and `c_1 > 0`. Let `ϱ` be the largest difference between the increments of two rows at time `T` over the same interval, for all rows that start within `c_1n(T)` of `Z`, and all intervals in a window of length `bl(N)`. Then*
`E min(1, ϱ/n(N)) <= C(1+b) t^(-1/(2+m)) (log t)^(1/2) + C/n(N)`,
*`C` depends on `c_1`, too. The same holds for all rows that satisfy the bounds of `𝓕_K(z)`, `K = C_5(log t)^(1/2)`.*
3. *(mixing) Let `Z` be the equilibrium of slope `u`. Let `φ`, `ψ` be functions of the increments of `Z` in two windows of length `bl(N)`, whose left ends are `Rl(N)` apart, `R >= 2`; let them be bounded by 1 and change by at most `ϱ/n(N)` if all increments over intervals in the window change by at most `ϱ`. Then for `N >= N_0`*
`|Cov(φ,ψ)| <= C(1+b)R^(-1/4) + C/n(N)`.

## 3. Proof of 1
Straight edges `e_0`, `e_1`, `e_2` of slopes `u`, `u+D`, `u+ΛD`; `e^-`, `e^+` of slopes `u-ηD`, `u+ηD`; and `E_+`. Four places: `z-ℓ`, `z`, `z+ℓ`, `z+2ℓ`. *None of the following speaks about `f`.* Except with probability `C exp(-cK²) + CT^(-8)`:
* **(H)** `e_0`, `e^-`, `e^+` are at these places within `r = εκM` of their lines. *(Lemma 3 with `s = D`; it fails with probability at most `A exp(-ακDr) <= C exp(-cK^(2+γ))`.)*
* **(W)** A *winner* for `e` at `x` is a place `y` with `e(y) + W^y_T(x) <= e_T(x) + β`. Winners exist at these places for `e_0`, `e_1`, `e_2`, and each of them lies within `5εS` of `x + Tv'(slope)` for `e_0`, `e_1`, and within `5εTμ_u(ΛD)` for `e_2`. *(Lemma 4 (b), with `s = D` and `s = ΛD`.)*
* **(I)** The increments of `e_0`, `e_1`, `e_2`, `E_+` over `[z-ℓ,z]` and `[z+ℓ,z+2ℓ]` are within `Dℓ/100` of slope times `ℓ`. *(By (a); `(Dℓ)²/ℓ = ζD²S`.)*
* **(P2)** for a pair of straight edges at these places, see Step 1.

**Step 1. What starts close stays close:** `|f_T(x) - e_(0,T)(x)| <= 5ηM` *at the four places, for all `f` in `𝓕_K(z)`; `e_0` starts along `λ_f`.* (Changing the height of a start changes nothing else, up to rounding.)
*From above.* Let `y` be a winner for `e_0` at `x`. As `x + TV - y* = x - z`, we have `|y-y*| <= (2ζ+5ε)S <= S`. So by order `f_T(x) <= f(y) + W^y_T(x) <= e_(0,T)(x) + β + 2ηM + C`.
*From below.* Let `e^-`, `e^+` have the height of `λ_f` at `y*`. Then `f >= min(e^-,e^+) - ηM - C`: on the right of `y*` the edge `e^-` has fallen by `ηD|y-y*|` below `λ_f`, on the left `e^+`. By order and (P2) `f_T(x) >= min(e^-_T,e^+_T)(x) - ηM - β - C`. By (H), and as `v(u) - v(u-ηD) <= ηDv'(u-ηD) <= ηD(V + S/T)`,
`e_(0,T)(x) - e^-_T(x) <= ηD(x-y*) + T( v(u)-v(u-ηD) ) + 2r + C <= ηD(x - z + S) + 2r + C <= 1.3ηM + 2r + C`.
The same for `e^+`. And `r <= ηM`. ∎

**Step 2. Two wedges in between.** Let `y_1` be a winner for `e_1` at `z-ℓ`, and `y_2` one for `e_2` at `z+2ℓ`.
*Order:* `y_2 < y_1`. For by (W) and the choice of `Λ`
`y_1 - y_2 >= T( v'(u+D) - v'(u+ΛD) ) - 3ℓ - 10εTμ_u(ΛD) >= (c_5 - 3ζ - 10ε)Tμ_u(ΛD) > 0`.
So every step of `W^(y_1)_T` is at most that of `W^(y_2)_T`.
*Left of the window,* over `[z-ℓ,z]`: by Step 1 and (I) `Δf_T <= Δe_(0,T) + 10ηM = Δe_(0,T) + Dℓ/10`, and `Δe_(1,T) >= Δe_(0,T) + Dℓ - Dℓ/50`. As `y_1` is a winner at the left end, `ΔW^(y_1)_T >= Δe_(1,T) - β`. So `ΔW^(y_1)_T > Δf_T`, and by (Sign) every step of `W^(y_1)_T` at `z` and on the right of `z` is at least that of `f_T`.
*Right of the window,* over `[z+ℓ,z+2ℓ]`: as `y_2` is a winner at the right end, `ΔW^(y_2)_T <= Δe_(2,T) + β < ΔE_(+,T)`, since the slopes differ by `ΛD`. By (Sign) every step of `W^(y_2)_T` on the left of `z+ℓ` is at most that of `E_(+,T)`.
Together, in the window, step by step: `f_T <= W^(y_1)_T <= W^(y_2)_T <= E_(+,T)`. The bound from below is the mirror image, with slopes on the left of `u`. *(The rule isn't its own mirror image; only the argument is mirrored.)* ∎

## 4. Proof of 2
`K = C_5(log t)^(1/2)`; for `N >= N_0` this is allowed, and for smaller `N` the last term is more than 1. If the window is longer than `ℓ`, then by (1), (2) `b >= ct^(2/(2+m))`, and nothing is to be shown. By (a′) with `x_0 = S` `Z` satisfies the bounds of `𝓕_K(z)` with half the constants, except with probability `C exp(-cK^(2+γ))`. As `ηM >= cηK^(1+γ)n(T)`, all rows within `c_1n(T)` of `Z` are then in `𝓕_K(z)`. Take equilibria `E_- <= E_+`, ordered step by step. On the event of 1 every `ϱ` is at most `X`, the increment of `E_+ - E_-` over the window. `X` is never negative, and
(3) `EX = 4ΛD · bl(N) = 4ΛKb (a_T/a_N) n(N) <= CKb t^(-1/(2+m)) n(N)`.
The exceptional events have probability at most `C/t + CT^(-8)`. ∎

*Rows with jumps,* as the glued rows of the plan: replace `g` by the largest path below it, `min_y (g(y) + |x-y|)`. It satisfies the bounds of `𝓕_K(z)` up to a constant if `g` does, as `|u| + ηD < 1`.

## 5. Proof of 3
The equilibrium keeps its law. So let `Z` start at the time 0, and look at the time `T = tN`. Let `K = C_5(log R)^(1/2)`, `L = C_6Tμ_u(2ΛD)`. By (R1) and (1) `L <= C_7K^m t^(2/(2+γ)) l(N)`; choose `t` such that the right side is `Rl(N)/8`. If `t < 2`, if `b > R/8`, or if the window is longer than `ℓ`, the claim is trivial: in the last case `b >= ct^(2/(2+m))`, while `R^(1/4)` is at most `Ct^(1/(2(2+γ)))` up to logarithms, which is less. By (1) and since `m < 2`
(4) `Kt^(-1/(2+m)) <= C (log R)^C R^(-(2+γ)/(2(2+m))) <= CR^(-1/4)`.

*First change.* Let `f` be a straight edge of slope `u`; its start is not random. By 1, at both windows, `Z_T` and `f_T` lie between the ordered equilibria `E_-`, `E_+`. By (3), (4) one may write `f_T` for `Z_T` in `φ` and in `ψ`, at the cost of `C(1+b)R^(-1/4) + CT^(-8)` in the mean.
*Second change.* Let `𝓢_1`, `𝓢_2` be the strips of all rings within `L` of the lines of speed `V` that lead to the left ends of the two windows. They are disjoint. Let `ω` be the noise, and `ω^i` the noise that agrees with `ω` in `𝓢_i` and is fresh elsewhere, with different fresh parts for `i = 1, 2`. *Claim: the increments of `f_T` in the window `i` for `ω` and for `ω^i` differ by at most a number with mean `C(1+b)R^(-1/4)n(N)`, up to an event of probability `R^(-1) + CT^(-8)`.*
Take `R` places that cut the window into equal pieces, or all places if there are fewer. For each of them use (T2) for `E_±`, with `a = 2κΛD`. By the proof of Lemma 3 `ω(a) <= εμ_u(2ΛD)`, so the condition holds for `L/4` and large `C_6`. The characteristic line of `E_±` is within `Tμ_u(2ΛD) + bl(N) <= L/2` of the middle of the strip. So the height of `E_±` at this place is the same for `ω` and `ω^i`, except with probability `A exp(-cD²L) <= C exp(-cK^(2+γ))`; for all `R` places at once at most `R^(-1)`, if `C_5` is large. Between neighbouring places the rows `E_±` keep to their slope up to a number `o` with mean at most `C(b/R)^(1/2)(log R)^(1/2)n(N)`, by (a). By 1, used for `ω` and for `ω^i`, over each interval in the window
`(increment of f_T for ω) - (increment of f_T for ω^i) <= (that of E_+ for ω) - (that of E_- for ω^i) <= X + 4o`,
with `X` as in (3), for `ω^i`. The same from the other side. ∎(claim)
*The end.* `φ` of `f_T` for `ω^1` and `ψ` of `f_T` for `ω^2` are independent, as `𝓢_1`, `𝓢_2` are disjoint and the start is not random. ∎

## 7. What I am least sure of
1. **(W) for every winner:** Lemma 4 of [P33] speaks of one good tip. Its part (b) uses (a) and straight edges that lie below all wedges at once; so it holds for every winner. *(agent 1 has written this out: `4ε` is enough.)*
2. **Section 5:** that (T2) may be used at the slopes `u ± 2ΛD` with constants that don't see `T`. It asks for a function `ω` with the four conditions (ω) at this slope; that is the one in the proof of Lemma 3.
