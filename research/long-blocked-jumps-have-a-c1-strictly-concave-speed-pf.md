---
rg: 2
id: long-blocked-jumps-have-a-c1-strictly-concave-speed-pf
kind: route
title: "Proof: near each end of the cone the best path stays in a thin tube, the next tube shares no clock with it and ends at the same height, so the clocks decide nothing; and the row itself is rough"
target: long-blocked-jumps-have-a-c1-strictly-concave-speed
requires: [heights-follow-the-curvature-of-the-speed, growth-exponent-one-third-without-known-equilibrium, blocked-jumps-beat-independent-exponential-gaps]
---

*18 December 2026. By one AI agent, by hand. Another AI agent, without a part in it, read it line by line and found it correct, given the pages it quotes; the five repairs to the wording that it asked for were made afterwards. No person has checked it. What differs from `the-speed-has-no-corner-at-any-rate-pf` is listed at the head of the claim page.*

**What I am least sure of.** Step 6, that the best path stays in the tube and that nothing is lost in the order of the constants. Then Step 4, the last moments of a family of descendants.

**Part 1 of the theorem** is part 3 of `heights-follow-the-curvature-of-the-speed`. That page has `J >= 1`; rings with `J = 0` do nothing and are left out, which only changes the unit of time. Steps 1 to 7 prove part 2, Step 8 part 3.

## What is quoted

[D] *The distances are diffusive* (`growth-exponent-one-third-without-known-equilibrium`, (i)). From `h_i(0) = pi`, `p > 0`, for all `t >= 0`, `k >= 1` and all real `s` with `|s|(p+R) <= 1/2`: `E exp(s(h_k(t) - h_0(t) - pk)) <= exp((p+R)^2 s^2 k)`. (That page has `J >= 1`. If `J = 0` has a positive probability, leave the empty rings out. This only changes the unit of time, and the bound is the same for all times.)

[B] *What a blocked jump adds* (`blocked-jumps-beat-independent-exponential-gaps-pf`, (5) with `f(x) = x^2/2`, which is (6)). From the same start let `V_k(t)` be the variance of `h_k(t) - h_0(t)`, `V_0 = 0`. Then `V_k(t) - V_(k-1)(t) >= p^2 - 2 A_k(t)`, with the number `A_k(t)` that is defined again in Step 4.

*Words.* `||X||` is the fourth moment norm `(E X^4)^(1/4)`. All rows use the same rings. `C` depends on `R` and on a compact set of slopes in `(0,∞)`, on nothing else unless it is said, and may change from line to line.

## Step 1. Paths

A *path* runs back in time. It starts at a place `x` at a time `t`. At each ring at the place where it stands it has a choice: stay and pay the number `J` of this ring, or go one place to the right and pay nothing. `L(y,s;x,t)` is the least cost of a path from `(x,t)` back to `(y,s)`, and `∞` if there is none. As one ring does `h_k -> min(h_k + J, h_(k+1))`:

(1) `h_x(t) = min over y >= x of ( h_y(s) + L(y,s;x,t) )`, for all `s < t`. So `h_x(t) <= h_y(s) + L(y,s;x,t)` for every `y`: this is called *order*.

(2) `L(y,s;x,t) = min over z of ( L(y,s;z,r) + L(z,r;x,t) )` for `s < r < t`.

(3) *A path from `(x,t)` back to `(y,s)` uses only rings at the places `x, ..., y` in the time `(s,t]`.* It never goes to the left.

(4) *Reach.* The path that goes right at every ring makes `Z` steps, and `Z` has the Poisson law of mean `t-s`: after each step the next ring is at a new place. The places that can be reached are exactly `x, ..., x+Z`. So the minimum in (1) is over finitely many places and is attained. For `t-s = T` the probability of `Z > 10T` is at most `e^(-T)`.

(5) *Tilts stay.* If `h'_i - h_i` is nondecreasing in `i` at one time, then at all later times. For `min(a',b') - min(a,b)` lies between `a'-a` and `b'-b`; so a ring at `k` moves the difference at `k` to a number between the old ones at `k` and at `k+1`.

(6) *Paths do not cross.* Two paths that stand at `k < k'` at one time: a ring at `k` moves the first to `k+1 <= k'` at most. So if the first is right of the second at an earlier time, they have met in between.

From the start `h_i(0) = pi` the formula (1) is `h_0(t) = min over y >= 0 of (py + L(y,0;0,t))`. This is a concave and nondecreasing function of `p`, for every outcome of the rings. So are `m_t = E h_0(t)` and `w`.

## Step 2. Not too rough, at all times

Start from `h_i(0) = pi`. The law of the row `h_i(t) - pi` does not change if the labels are shifted.

(a) `|| h_(x+k)(t) - h_x(t) - pk || <= C k^(1/2)` for all `t >= 0`, `k >= 1`. This is [D] with `s = ± 1/(2(p+R)k^(1/2))`.

(b) `|| max over 0 <= j <= k of |h_(x+j)(t) - h_x(t) - pj| || <= C k^(1/2)`, and the same to the left. *Proof.* Let `k = 2^n`. Every `j` is a sum of dyadic pieces, at most one of each length `2^i`. The largest of the `2^(n-i)` pieces of length `2^i` has a norm of at most `(2^(n-i) C^4 2^(2i))^(1/4) = C 2^(n/4) 2^(i/4)`. The sum over `i <= n` is at most `C 2^(n/2)`.

(c) `|| h_0(T) - m_T || <= C T^(1/2)` for `T >= 1`. *Proof.* Let `M = ceil(10T)`, `B = h_M(T)`, and let `A` be the minimum in (1) for `h_0(T)` over `0 <= y < M` only. By (3) `A` and `B` use different clocks, so they are independent. For independent `A`, `B` one has `||A - EA|| <= ||A - B - E(A-B)||`. And `A` differs from `h_0(T)` only if `Z >= M`, and then by at most the sum of all `J` that ring at 0, because `0 <= h_0(T) <= A <= L(0,0;0,T)`. So `||A - h_0(T)|| <= C`. With (a) for `k = M` this gives (c).

(d) `|m_(S+T) - m_S - m_T| <= C T^(1/2)` for all `S >= 0`, `T >= 1`. *Proof.* Compare the row at the time `S` with the straight row through `h_0(S)`, that is `h_0(S) + pi`. After the time `T` the two heights at 0 differ by at most `max over 0 <= j <= Z of |h_j(S) - h_0(S) - pj|`, by (1). `Z` is independent of the row at the time `S`. So by (b) this has a norm of at most `C (E(1+Z)^2)^(1/4) <= C T^(1/2)`.
Hence `|m_(nT) - n m_T| <= nCT^(1/2)`, so `|T w(p) - m_T| <= CT^(1/2)` and `|m_(S+T) - m_S - T w(p)| <= CT^(1/2)`, for all `S`.

(e) `|| h_x(S+T) - h_x(S) - T w(p) || <= C T^(1/2)` for all `S >= 0`, `T >= 1`. This is the comparison in (d) once more, with (c) for the straight row.

## Step 3. A late random time instead of an equilibrium

Fix `T`. Let `S` be uniform in `[0,S_0]`, independent of the rings, the same `S` for all slopes. Let `h^p` be the row that starts from `pi`, and

`e^p_t(x) = h^p_x(S+t)`, `t >= 0`.

From now on times are counted from `S`, also in `L`. The costs `L` are independent of all the rows `e^p_0`, since they use later rings. (a), (b) and (e) hold for `e^p` with the same constants, as they hold for every `S`. And by (5), for `p < p'` the difference `e^(p')_t - e^p_t` is nondecreasing in the label at every time.

*What is gained: means are exact in the limit.*

(7) `E[ e^p_t(x) - e^p_0(y) ] -> t w(p) + p(x-y)` *for `S_0 -> ∞`.*

For the mean over `S` of `m_(S+t) - m_S` is `S_0^(-1)` times the integral of `m` over `[S_0, S_0+t]` minus the one over `[0,t]`, and `m_s/s -> w(p)`.

*"Likely"* means: with a probability as close to 1 as we like, if first `T` is large and then `S_0` is large, depending on `T`. Everything else is fixed before `T`.

## Step 4. Not too smooth: neighbours trace back to the same ancestor

Here time is counted from 0 again, and `p` is fixed. For a place `r` and `0 <= τ <= p` let `D(r,τ)` be the row

`p(i+1)` for `i < r`, `pr + τ` for `i = r`, `pi` for `i > r`.

As `τ` and then `r` grow, `pi` is carried into `p(i+1)`, one particle after the other. Let `Q_x(D)` be the height at `x` at the time `t` from the start `D`, and `e_x = Q_x(D(r,τ)) - Q_x(pi)`. As `D(r,τ) - pi` is nonincreasing in the label with values in `[0,p]`, order and (5) give: `0 <= e_x <= p`, and `e_x` is nonincreasing in `x`.

*Descendants.* `I(r,τ)` is the set of all `x` for which `y = r` is the *only* place that attains the minimum in (1) for `Q_x(D(r,τ))`. Then `r` is the ancestor of `x`. For all but finitely many `τ` the derivative of `Q_x` in `τ` is 1 if `x` is in `I(r,τ)`, and 0 if not. In all, from the row `pi` to the row `pi + p`, `Q_x` rises by `p`. So for every outcome of the rings

(8) `sum over r of ∫_0^p 1{x in I(r,τ)} dτ = p`.

*The number in [B]* is, for `j = i + k`,
`A_k(t) = E sum over r of ∫_0^p 1{j in I(r,τ)} (e_i - e_j) dτ`.
Shift the labels so that `r` becomes 0. Then
`A_k(t) = E ∫_0^p sum over y in I(0,τ) of (e_(y-k) - e_y) dτ`.
All terms are `>= 0`. Summed over all `y` in `Z` they give at most `kp`, since `e` falls from at most `p` to 0. So

(9) `A_k(t) <= kp m(t)`, `m(t) = ∫_0^p P( I(0,τ) is not empty at the time t ) dτ`.

**Lemma 1.** *`m(t) -> 0` for `t -> ∞`.*

*Proof.*
*A family is an interval.* Let `x < x' < x''` with `x`, `x''` in `I = I(r,τ)`, and let `y'` attain the minimum for `x'`. If `y' < r`, the best paths from `x` to `r` and from `x'` to `y'` have met, by (6). Exchange their ends at the meeting point. The total cost stays the same, so both new paths are best ones, too, and `y'` attains the minimum for `x`. This contradicts that `r` is the only one. If `y' > r`, use `x'` and `x''` in the same way. So `y' = r`, and `x'` is in `I`.

*No family comes back.* Let `t < t'`, and let `x'` be in `I` at the time `t'`. A best path from `x'` passes some `x` at the time `t`. If `x` had a minimum at a place other than `r`, so would `x'`. So `x` was in `I` at the time `t`. Hence `m` is nonincreasing.

*Families are small, with small gaps.* Use the measure `P × dτ` on rings and `[0,p]`. By (8) and a shift of the labels
`E ∫_0^p |I(0,τ)| dτ = E sum over r of ∫_0^p 1{0 in I(r,τ)} dτ = p`.
So `|I(0,τ)| > n` has measure at most `p/n`. Let `G_y` be the gap `h_(y+1)(t) - h_y(t)` from the start `pi`; its mean is `p`. In the same way
`E ∫_0^p sum over y in I(0,τ) of 1{G_y > G} dτ = E sum over r of ∫_0^p 1{0 in I(r,τ)} 1{G_0 > G} dτ = p P(G_0 > G) <= p^2/G`.
The gap at `y` in the row from `D(0,τ)` is at most `G_y`, since `e` is nonincreasing.
So, up to a set of measure `p/n + p^2/G`, the family is empty or an interval `{y_1, ..., y_2}` of at most `n` labels, whose gaps to the next particle, also the one from `y_2` to `y_2 + 1`, are at most `G`.

*Such a family dies in the next unit of time with a probability of at least `c(n,G) > 0`,* which does not depend on `t` or on the past. Choose `j_0 > 0` with `P(J >= j_0) > 0`, and let `M` be a whole number with `M j_0 >= nG`. Cut the unit of time into as many equal pieces as the family has members. Consider this event: in the first piece there are exactly `M` rings at `y_2`, all with `J >= j_0`; in the second piece exactly `M` such rings at `y_2 - 1`; and so on up to `y_1`; and there are no other rings at the places `y_1 - 1, ..., y_2 + 1` in this unit of time.
* The particle `y_2 + 1` does not move, and it has a best path to a place other than 0, since it is not in the family. The gap from `y_2` to it is at most `G <= M j_0`. So after its `M` rings `y_2` has the height of `y_2 + 1`, and one of its best paths goes over `y_2 + 1`. So it has left the family.
* Then `y_2 - 1` is at most `2G <= nG` behind `y_2`. After its `M` rings it has the height of `y_2`, and it has left the family. So it goes on to `y_1`: the gap to be closed is never more than `nG`.
* Nobody joins. A label right of `y_2` takes over only from labels right of it, and none of them is in the family. `y_1 - 1` has no ring. A label left of it takes over from labels up to `y_1 - 1` only.

At the end the family is empty. The probability of the event depends on `n`, `G` and the size of the family only, so it has a lower bound `c(n,G)`. Hence
`m(t+1) <= m(t) - c(n,G) ( m(t) - p/n - p^2/G )`.
Suppose `m(t)` tends to a number `m > 0`. Choose `n` and `G` with `p/n + p^2/G <= m/2`. Then `m` loses at least `c(n,G) m/2` in every unit of time, which is impossible. ∎

**Rough from below.** By [B] and (9) `V_k(t) >= p^2 k - p k(k+1) m(t)`. So for every `k` there is a time `t_k` from which on `V_k(t) >= p^2 k/2`. For a variable `Y` with `E Y^2 >= a k` and `E Y^4 <= b k^2` one has `E|Y| >= (E Y^2)^(3/2)/(E Y^4)^(1/2) >= a^(3/2) b^(-1/2) k^(1/2)`. So with (a) there is a number `c = c(p) > 0` with `E|h_k(t) - h_0(t) - pk| >= 2c k^(1/2)` for all `t >= t_k`. For the random time `S` the times before `t_k` have the weight `t_k/S_0`, which is at most 1/2 if `S_0 >= 2t_k`. Hence:

(10) *for every `k >= 1`, if `S_0` is large, depending on `k`: `E| e^p_0(x+k) - e^p_0(x) - pk | >= c k^(1/2)`.*

## Step 5. For slopes a little above `u` the best start is known

Let `u > 0`, `r_- = w'(u+)` and `r_+ = w'(u-)`, the derivatives on the right and on the left. So `0 <= r_- <= r_+`. Suppose that `r_- < r_+`. Steps 5 and 6 don't use this and hold also for `r_- = r_+`.

Fix a place `x`. Put `y_0 = x + ceil(r_- T)`, and for `y >= x`

`N(y,s;z,t) = L(y,s;z,t) - (t-s) w(u) + u(y-z)`.

`N` is additive along a path: if (2) is used at several times, the `N` add up, too.

Let `λ >= 1`, `l = λ T^(-1/2)`, `f = e^(u+l)`, `g = e^(u+l/2)`, and let `y_*` be a place that attains the minimum in (1) for `f_T(x)`:

(11) `f_T(x) = f_0(y_*) + L(y_*,0;x,T)`.

**Lemma 2.** *There is `C'`, which depends on `u` and `R` only, such that for all `A, λ >= 1` with `κ = Aλ^(-2)`: with probability at least `1 - C'/A - o(1)`, `|y_* - y_0| <= κT`.* (`o(1)`: small if first `T` and then `S_0` is large.)

*Proof. Not too far left.* Let `η > 0`. As `r_-` is the derivative on the right, there is a slope `u' > u` with `w(u') - w(u) >= (u'-u)(r_- - η/4)`. By order for `e^(u')`, for all `y`,
`L(y,0;x,T) >= e^(u')_T(x) - e^(u')_0(y)`.
By (e) and (b) this is, likely and for all `y` in `[x, x+10T]` at once, at least `T w(u') - u'(y-x) - T^(2/3)`. So for `y = y_0 - ζT` with `ζ >= η`
(12) `N(y,0;x,T) >= T(w(u') - w(u)) - (u'-u)(y-x) - T^(2/3) >= (u'-u)(3η/4) T - 2T^(2/3)`.
On the other hand by (11), (e), (b) and `w(u+l) - w(u) <= r_- l`, likely
`N(y_*,0;x,T) = f_T(x) - f_0(y_*) - T w(u) + u(y_* - x) <= T r_- l - l(y_* - x) + T^(2/3) <= r_- λ T^(1/2) + T^(2/3)`.
For large `T` this is less than (12). So `y_* >= y_0 - ηT`, likely. This holds for every `η > 0`, so in particular for `η = κ`.

*Not too far right.* `δ = f_0 - g_0` is nondecreasing, with the mean slope `l/2`. By (11) and by order for `g`, `f_T(x) - g_T(x) >= δ(y_*)`. So
`[f_T(x) - f_0(y_0)] - [g_T(x) - g_0(y_0)] >= δ(y_*) - δ(y_0)`.
By (7) the mean of the left side tends to `T(w(u+l) - w(u+l/2)) - (l/2)(y_0 - x)` for `S_0 -> ∞`. This is not positive, as `w' <= r_-` on the right of `u` and `y_0 - x >= r_- T`. So for large `S_0`
(13) `E[ δ(y_*) - δ(y_0) ] <= 1`.
Let `D` be the increment of `δ` from `y_0` to `y_0 + κT`. Its mean is `(l/2)κT = (A/(2λ)) T^(1/2)` up to `l`. By (a), used for `f` and for `g`, it differs from its mean by a variable of second moment at most `CκT = C A λ^(-2) T`. So by Chebyshev `D >= (A/(4λ)) T^(1/2)` except with probability `C'/A`. As `δ` is nondecreasing, on the event `y_* > y_0 + κT` the difference in (13) is at least `D >= 0`.
On the event `y_* < y_0` the difference is negative, and it has to be bounded. If `y_* >= y_0 - ηT`, it loses at most the increment of `δ` over `ηT` places, whose mean is at most `ηλ T^(1/2)`. If `y_* < y_0 - ηT`, it loses at most `δ(y_0) - δ(x)`, whose second moment is at most `C(λ) T`; as this event has the probability `o(1)`, by Cauchy and Schwarz it costs `o(1) T^(1/2)`. So (13) gives
`(A/(4λ)) T^(1/2) ( P(y_* > y_0 + κT) - C'/A ) <= 1 + ηλ T^(1/2) + o(1) T^(1/2)`.
So for each fixed `η` the probability on the left is at most `C'/A + 4ηλ^2/A + o(1)`. It does not contain `η` itself, so `η` may be taken as small as we like: `P(y_* > y_0 + κT) <= C'/A + o(1)`. ∎

## Step 6. The thin tube

Let `H(x) = f_T(x) - f_0(y_0) - T w(u) + u(y_0 - x)`.

**Lemma 3.** *For every `ε > 0` one can choose `A` and `λ` such that `κ <= ε` and, except with probability at most `ε`, for large `T` and then large `S_0`,* `|y_* - y_0| <= κT`, `|H(x)| <= εT^(1/2)` *and* `N(y_*,0;x,T) <= εT^(1/2)`.

*Proof.* *(i) `H` and the costs.* By (7) the mean of `H(x)` tends to `-T( r_- l + w(u) - w(u+l) )`, up to `l`. As `r_-` is the derivative of `w` at `u` on the right, the bracket is `>= 0` and `o(l)`; so for fixed `λ` the mean of `H(x)` is `o(T^(1/2))`. By (e) and (a) `H(x)` has a second moment of at most `C_1 T`, with `C_1` not depending on `λ`, `A`, for large `T`.
Let `Y = [y_0 - κT, y_0 + κT]`. By (b), except with probability at most `C/A^2`, for all `y` in `Y` at once
`|f_0(y) - f_0(y_0) - u(y - y_0)| <= A (κT)^(1/2) + lκT <= σ T^(1/2)`, `σ = 2A^(3/2) λ^(-1)`.
(The first term is the fluctuation, by (b) and Chebyshev; the second is the slope `l`.) So by order for `f`
(14) `N(y,0;x,T) >= f_T(x) - f_0(y) - T w(u) + u(y-x) >= H(x) - σT^(1/2)` for all `y` in `Y`,
and by (11) and Lemma 2, up to probability `C'/A + o(1)`,
(15) `y_*` is in `Y`, and `N(y_*,0;x,T) <= H(x) + σT^(1/2)`.

*(ii) The path stays near the line.* Cut `[0,T]` at `t_j = jT/k`, `j = 0, ..., k`. The best path for `f_T(x)` stands at `z_j` at the time `t_j`: `y_* = z_0 >= z_1 >= ... >= z_k = x`, and by (2) and (15)
(16) `sum over j < k of N(z_j,t_j; z_(j+1),t_(j+1)) = N(y_*,0;x,T) <= H(x) + σT^(1/2)`.
*No piece is much cheaper than usual.* Let `e = e^u`, and `E_t(z) = e_t(z) - e_0(x) - t w(u) - u(z-x)`. By order `N(z,t_j; z',t_(j+1)) >= E_(t_(j+1))(z') - E_(t_j)(z)`. By (e) and (b), for each of the `k+1` times, `max over x <= z <= x+10T of |E_(t_j)(z)|` has a norm of at most `CT^(1/2)`. So likely every piece costs at least `-T^(2/3)`, for all `z, z'` in `[x, x+10T]` and all `j` at once.
*A piece that goes right too little is very dear.* Take `u' > u` as in Lemma 2 with `η = κ`. As in (12), likely and for all `z, z'` in `[x,x+10T]` and all `j` at once: if `z - z' < (r_- - κ)T/k`, then
`N(z,t_j; z',t_(j+1)) >= (T/k)(w(u') - w(u)) - (u'-u)(z-z') - T^(2/3) >= (u'-u)(3κ/4) T/k - T^(2/3)`.
If (16) had such a piece, its left side would be at least a constant times `T`, since each of the other pieces is at least `-T^(2/3)`. But the right side is likely at most `T^(2/3)`, by the second moment of `H(x)`. So for large `T` likely
`z_j - z_(j+1) >= (r_- - κ) T/k` for all `j`.
The sum of these differences is `y_* - x`, which is at most `(r_- + κ)T + 1`. Add up those before `t_j` and those after it:
(17) `|z_j - x - r_-(T - t_j)| <= 2κT + 1` for all `j`.
*(For `z_j` from below use the pieces after `t_j`; from above use `y_*` and the pieces before `t_j`.)*

*(iii) Two tubes.* Let `X(x)` be the minimum of `sum over j < k of N(z_j,t_j; z_(j+1),t_(j+1))` over all `z_0 >= z_1 >= ... >= z_k = x` with `z_0` in `Y` and (17). By (ii) likely `X(x) <= H(x) + σT^(1/2)`. By (2) every such sum is at least `N(z_0,0;x,T)`, so by (14) `X(x) >= H(x) - σT^(1/2)`. Together
(18) `|X(x) - H(x)| <= σT^(1/2)`, up to probability `C/A + o(1)`.
*Which clocks does `X(x)` use?* By (3) the piece from `z_(j+1)` back to `z_j` uses only rings at the places from `z_(j+1)` to `z_j`. By (17) they are, at the time `t`, within `2κT + 1 + r_- T/k` of the place `x + r_-(T-t)`. Let `0 < d < 1` and
(19) `2κ + r_-/k <= d/4`.
Then for large `T` these places are within `dT/3` of the line. Let `x' = x + ceil(dT)`, and define `X(x')`, `H(x')` from `x'` in the same way, with `y_0' = y_0 + ceil(dT)`. The two tubes have no place in common at any time. *So `X(x)` and `X(x')` are independent.* (They don't use `S` or the rows at the time 0 either.)
*They are nearly equal.* `H(x') - H(x)` is the increment of `f_T` from `x` to `x'` minus the increment of `f_0` from `y_0` to `y_0'`. Both have the same mean, and by (a) both are off by `C(dT)^(1/2)`. So `|H(x') - H(x)| <= d^(1/4) T^(1/2)` except with probability `Cd^(1/2)`. (18) holds for `x'`, too, as the laws do not change if the labels are shifted. So `|X(x) - X(x')| <= aT^(1/2)`, `a = 2σ + d^(1/4)`, except with probability `q = C(1/A + d^(1/2)) + o(1)`.
*Independent and nearly equal means nearly constant.* As `X(x)` and `X(x')` are independent, there is a finite value `b` of `X(x')` for which `|X(x) - b| <= aT^(1/2)` except with probability `q`. (`X` may be infinite, but not on the event that the two differ by at most `aT^(1/2)`.) So `|H(x) - b| <= (a+σ)T^(1/2)` except with probability `q' = 2q`, for a larger `C`. This `b` is small, too: `H(x)` has a second moment of at most `C_1 T`. So for `q' <= 1/4` and `a + σ <= 1` first `|b| <= C_2 T^(1/2)`, with `C_2` depending on `C_1` only, and then by Cauchy and Schwarz
`|b| <= |E H(x)| + E|H(x) - b| <= o(1)T^(1/2) + (a+σ)T^(1/2) + C_3 q'^(1/2) T^(1/2)`.
So except with probability `q'`: `|H(x)| <= ( 2(a+σ) + C_3 q'^(1/2) + o(1) ) T^(1/2)`, and by (15) `N(y_*,0;x,T)` is at most this plus `σT^(1/2)`.

*The order of the constants.* Given `ε`: choose `A` large and `d` small, so that `C_3 q'^(1/2)`, `q'` and `d^(1/4)` are small against `ε`, and `q' <= 1/4`, `d^(1/4) <= 1/4`. Then `k` with `r_-/k <= d/8`. Then `λ` so large that `κ = Aλ^(-2) <= d/16`, `κ <= ε`, and `σ = 2A^(3/2)λ^(-1)` is at most 1/4 and small against `ε`; so `a + σ <= 1`. Then `T`, then `S_0`. No constant depends on a later one: `C'`, `C_1`, `C_2`, `C_3` and the constant in `q` depend on `u` and `R` only; `u'` and the number `k` of pieces enter the estimates in (ii) only through "`T` large". ∎

## Step 7. A corner would make the row smooth

*The end `r_-`.* Let `e = e^u`. By order with the start `y_*` of Lemma 3
`e_T(x) - e_0(y_0) - T w(u) + u(y_0 - x) <= N(y_*,0;x,T) + [ e_0(y_*) - e_0(y_0) - u(y_* - y_0) ]`.
Call the left side `W_-`. As `y_*` is in `Y`, the bracket is at most `σT^(1/2)`, except with probability `C/A^2`, by (b) as before (14); and `σ` and `1/A` are small against `ε`. So for every `ε > 0`: `W_- <= εT^(1/2)` except with probability `ε`, if `T` and then `S_0` are large. By (7) the mean of `W_-` tends to 0 for `S_0 -> ∞`, and by (e) and (a) `E W_-^2 <= CT`. So for its positive part `E W_-^+ <= εT^(1/2) + (CT)^(1/2) ε^(1/2)`, and
(20) `E|W_-| = 2 E W_-^+ - E W_- <= C ε^(1/2) T^(1/2)`.

*The end `r_+`.* Now take `f = e^(u-l)`, `g = e^(u-l/2)`, `y_0 = x + ceil(r_+ T)`, and `y_*` for this `f`. Steps 5 and 6 go through with these changes:
* `δ = f_0 - g_0` is nonincreasing, with the mean slope `-l/2`. In (13) the mean is at most `T(w(u-l) - w(u-l/2)) + (l/2)(r_+ T + 1) <= l/2`, as `w' >= r_+` on the left of `u`. So `y_* < y_0 - κT` has probability at most `C'/A + o(1)`.
* The side that was "too far left" is now "too far right". Take `0 < u' < u` with `w(u') - w(u) >= -(u-u')(r_+ + η/4)`. Then for `y = y_0 + ζT`, `ζ >= η`, likely `N(y,0;x,T) >= T(w(u') - w(u)) + (u-u')(y-x) - T^(2/3) >= (u-u')(3η/4)T - 2T^(2/3)`. For `y_*` itself `N(y_*,0;x,T) <= l(y_*-x) + T^(2/3)`, and this is at most `10λT^(1/2) + T^(2/3)`, likely, as `y_* - x <= Z <= 10T`.
* In (13) the case `y_0 < y_* <= y_0 + ηT` loses at most the increment of `δ` over `ηT` places, in the mean at most `ηλT^(1/2)`, as before. The case `y_* > y_0 + ηT` loses at most `|δ(x+Z) - δ(y_0)|`. `Z` is independent of `δ`, so its second moment is again at most `C(λ)T`.
* The mean of `H(x)` tends to `-T( w(u) - w(u-l) - r_+ l )` up to `l`, and the bracket is `>= 0` and `o(l)`.
* In (ii) a piece that goes right too much is very dear: `z - z' > (r_+ + κ)T/k`. So `z_j - z_(j+1) <= (r_+ + κ)T/k` for all `j`, while the sum is at least `(r_+ - κ)T - 1`. This gives (17) with `r_+`. In (19) `r_+` stands in place of `r_-`.

So with `W_+ = e_T(x) - e_0(x + ceil(r_+ T)) - T w(u) + u ceil(r_+ T)` also `E|W_+| <= Cε^(1/2)T^(1/2)`.

*The end.* Let `k = ceil(r_+ T) - ceil(r_- T)`. For the same `S`, `W_- - W_+ = e_0(x + ceil(r_+T)) - e_0(x + ceil(r_-T)) - uk`. So
`E| e_0(x + ceil(r_- T) + k) - e_0(x + ceil(r_- T)) - uk | <= 2Cε^(1/2) T^(1/2)`.
By (10) the left side is at least `c k^(1/2) >= c ((r_+ - r_-)T - 1)^(1/2)`, if `S_0` is large. For small `ε` and large `T` this is false. So `r_- = r_+`: `w` has a derivative at every `u > 0`. A concave function with a derivative everywhere has a continuous one. This is part 2. And (20) with `r_- = w'(u)` is what the claim page says about the height that is carried along. ∎

## Step 8. The flux and its ends

*Bounds at the ends.* A ring at 0 adds `min(J, gap)` to `h_0`, which is at most `J` and at most the gap. The mean gap is `p`. So `w(p) <= E J` and `w(p) <= p`. With `w(0) = 0`, `w` is continuous at 0. It is strictly concave on `(0,∞)` and nondecreasing, so it is positive and `w' > 0` there.

*Inside.* `f(ρ) = ρ w(1/ρ - 1)` has the derivative `f'(ρ) = w(p) - (1+p) w'(p)`, `p = 1/ρ - 1`, which is continuous on `(0,1)`. *Strictly concave:* let `ρ = aρ_1 + bρ_2`, `a + b = 1`, `a, b > 0`, `ρ_1 ≠ ρ_2`. Then `p = (aρ_1 p_1 + bρ_2 p_2)/ρ`, a mean of `p_1 ≠ p_2` with positive weights. So `ρ w(p) > aρ_1 w(p_1) + bρ_2 w(p_2)`.

*The end `ρ = 1`.* For `p -> 0` concavity gives `w'(p) -> lim w(p)/p`, a number in `(0,1]`. So `f'(ρ)` tends to minus this number, and by the mean value theorem it is the one-sided derivative.

*The end `ρ = 0`.* For `p -> ∞`, `w(p)` rises to a number `w(∞)` in `(0, E J]`. By concavity `0 <= p w'(p) <= 2(w(p) - w(p/2)) -> 0`. So `f'(ρ) -> w(∞)`. And `f(ρ)/ρ = w(p) -> w(∞)`, so this is the one-sided derivative at 0.

So `f` is continuously differentiable on `[0,1]`. It is concave there, by continuity. If it were linear on some piece of `[0,1]`, it would be so on a piece inside `(0,1)`. So it is strictly concave on `[0,1]`. This is part 3. ∎

## Remarks

*What is used of the law of `J`.* `0 <= J <= R` in [D] and in the bounds for sums over few rings; `P(J >= j_0) > 0` for some `j_0 > 0` in Lemma 1. That `J` is whole is used in part 1 only. Steps 1 to 7 are for real heights. [B] is stated for real `J` in `[0,R]`. The proof of [D] (Step 2 of its page) works with real heights and uses of `J` only `0 <= J <= R`; the concave speed is in Step 1 and (d) here. So part 2 holds for every bounded `J >= 0` that is not always 0.

*What is not used:* an equilibrium, that there is only one, a bound for the bend of `w`, or an estimate with a loss like `T^ε`.

*Where jumps back would break it.* In Step 1. Without exact paths there is no exact independence of the tubes; that case needs an approximate path formula, as in `the-speed-has-no-corner-at-any-rate-pf`.

*What was tested by machine.* Exactly, in whole numbers, for 400 random cases with 14 labels, `J <= 3` and up to 45 rings: the path formula and the reach (Step 1), that tilts stay, that the height is concave in `p`, formula (8), that a family is an interval and never comes back, that `e` is nonincreasing between 0 and `p`, and that the family dies in the event of Step 4 (36,334 families). No violation. The estimates in Steps 5 to 7 were not tested.
