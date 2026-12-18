---
rg: 2
id: k-exclusion-has-a-strictly-concave-flux-proof
kind: route
title: "Proof: a straight flux would put too much noise on a narrow strip; and extra particles never overtake, which gives the size of the bend and the exponent"
target: k-exclusion-has-a-strictly-concave-flux
requires: [neighbour-rules-have-diffusive-distances]
---

*17 December 2026, by AI agents, by hand. Part A is by a second agent. A third one read an earlier version in full and compared this one with it: correct after small repairs, which are in; the author of Part B read this version line by line: correct. It is also proved in Lean, without any hypothesis (`fluxTheorem` in `GroupApproximation/KExclusion/Main.lean`); Part B is not. Part B was read by two others, every step worked out again: correct; a few wordings were made more precise after that. No person has checked either part.*

**What I am least sure of.** In Part A the passage from finitely many clocks to the line, in Steps A3 and A4. In Part B Step 2, the four cases in which a ring moves an extra particle. Then, in Step 4, that the extra particles in the second half can be put in one after the other.

**Quoted.** [N] is `neighbour-rules-have-diffusive-distances`. Besides: Mecke's formula for Poisson processes and its consequence for the derivative in the rate, and the inequality of bounded differences.

# Part A. The flux is strictly concave

*This proves the first sentence of part 1 and needs nothing from Part B. It gives no size for the bend.*

**Why.** Suppose the flux is a straight line near some density. Compare the row with rows that are a little thinner and a little denser. If a ring is felt at a far bond, the row has gained on both of them. But over a straight piece the gains are known up to the fluctuations, so this is possible only close to one line in space and time. Independent clocks on a narrow strip make much noise. The same strip shows that far bonds are nearly independent, and between them the number of particles varies little: there is little noise. The two do not fit together.

*Words in Part A.* `C`, `c` are positive constants, uniform for densities in a compact part of `(0,K)`; they may change from line to line. `η = 1/100`. The order of choices: a compact set, the order `r` of the moments, the constants, `T` large, then `λ` and `u`, and for this `T` the size of the box.

### Step A1. Rings and minima

`h_i - h_(i-1)` is the number of particles at `i`. Heights may be any real numbers. A ring at `i` does `h_i -> min( h_i + 1, h_(i+1), h_(i-1) + K )`. A height is *admissible* if all its steps are in `[0,K]`. Let `Q` be what finitely many rings do, one after the other. For all real `h`, `e`:

(a) `Q` is nondecreasing and `Q(h + c) = Q(h) + c`; so heights that differ by at most `D` do so for ever.
(b) `Q(min(h,e)) = min(Q(h), Q(e))`.
(c) Every `Q_z` is a concave function of `h`.
(d) If `h - e` is nondecreasing in the place, so is `Q(h) - Q(e)`. (*`e` has fewer particles than `h`, everywhere.*) With `e = 0` and `e_i = Ki`: admissible heights stay admissible.

For one ring each of them is seen from the three terms of the minimum. For admissible heights a ring raises `h_i` by a number in `[0,1]`.

**(A1) What a felt ring says.** Let `R_y` be the ring at `y`, and `Q_z(R_y h) > Q_z(h)`. *Then `Q_z(h) - h_y >= Q_z(e) - e_y` for every `e` that has fewer particles than `h` everywhere, and for every `e` that has more.*
*Proof.* Let `e` have fewer. Let `h'` be `h + 1` from `y` on to the right and `h` elsewhere; then `Q_z(h') > Q_z(h)`. Let `g = max(h, e + h_y - e_y)`. From `y` on to the right `g = h`. So `min(g,h') = h`, and by (b) `Q_z(h)` is the smaller one of `Q_z(g)` and `Q_z(h')`. So it is `Q_z(g)`, and this is at least `Q_z(e) + h_y - e_y`. If `e` has more, do the same with `h + 1` from `y` on to the left. ∎

### Step A2. Finitely many clocks

Let only the clocks in a finite set `Λ` ring, at rate 1. `P_t F(h)` is the mean of `F` at the time `t` from the start `h`, `L` the generator, `D_y F(h) = F(R_y h) - F(h)`. The start is admissible.

(A2) For `F = P_r h_z` and `z` in `Λ`: `0 <= D_y F <= 1`, and `sum_y D_y F = L P_r h_z = P_r L h_z` is the mean raise by a ring at `z` after the time `r`. It is in `[0,1]`.

(A3) `Cov( F(h(T)), G(h(T)) ) = ∫_0^T E sum_y D_y(P_(T-s)F) · D_y(P_(T-s)G) (h(s)) ds`. For the derivative of `P_s( P_(T-s)F · P_(T-s)G )` in `s` is `P_s` of the sum.

(A4) `E exp( θ (h_z(T) - E h_z(T)) ) <= exp( T (e^θ - 1 - θ) )` for all real `θ`. For let `F_s = P_(T-s) h_z`. The derivative of `P_s exp(θ F_s)` is `P_s` of `exp(θ F_s) sum_y ( exp(θ D_y F_s) - 1 - θ D_y F_s )`, and by (A2) the sum is at most `e^θ - 1 - θ`. So for `T >= 1` the centred moments of order `r` are at most `C_r T^(r/2)`.

### Step A3. The line

**Start.** `h_i(0) = ui`, exactly. More clocks give larger heights, and `h_z` rises at most as often as the clock at `z` rings. So all means below converge when the box `Λ = [-n,n]` grows, and on the line all places are alike: `E h_z(T) = uz + m_T(u)`, `0 <= m_T <= T`, and `m_T` changes by at most `t` in a time `t`. *In a large box the means are right up to 1 for all `|z| <= Z` and all times up to `T`; places farther away are treated in Step A4.*

**Numbers.** `E|h_(z+k)(T) - h_z(T) - uk|^r <= C_r k^(r/2)` for all `k >= 1` and all `T`. K-exclusion is a rule of [N] with `R = 1`: `max( b, min( b+1, c, a+K ) )` is nondecreasing in `a, b, c`, commutes with constants, and for `a <= b <= c` lies between `b` and `c` and is at most `b+1`; for admissible heights it is what a ring does. [N] says this for the start `floor(ui + θ)`. It differs from ours by at most 1, by (a) for ever, and the constant takes this up.

**The flux.** By (c) `m_T` is concave in `u`. By (c) and Jensen's inequality for the rings after the time `S`, `m_(S+T) <= m_S + m_T`. So `m_T/T` converges, to `f(u)`, say; `f` is concave, and `m_T >= T f`. An evenly spread start of the density `u` differs from ours by a constant, so by (a) `f` is the flux.

**`m_T <= T f + C T^(1/2+η)`.** *Proof.* Let `λ = T^(-1/2)` and `G = sup_y ( uy + m_T - h_y(T) - λ|y| )_+`. As `h_y(T) >= uy` and `m_T <= T`, only `|y| <= T^(3/2)` count. We have `h(T) >= m_T - G +` the smaller one of the two lines of slope `u - λ` and `u + λ`. So by (a) and (b) `h_0(2T) >= m_T - G +` the smaller one of two heights at the time `T` from these lines. Their means are at least `m_T(u) - C T λ`, their fluctuations at most `C T^(1/2)`. And `E G <= C T^(1/2+η)`: for `y = 0` by (A4), for `|y| <= T^(1+η)` by Numbers with a high moment, and for larger `|y|` because there `λ|y| >= T^(η/2) |y|^(1/2)`. So `2 m_T - m_(2T) <= C T^(1/2+η)`. Divide by `2T` and add up over `T, 2T, 4T, ...` ∎

**A ring at 0 raises `h_0` by at least `c` in the mean, at every time.** *Proof.* Let `u` be in `[d, K-d]`, `x_i = h_i - h_(i-1)`, `δ = min(1, d/2)`. The raise at `i` is `min(1, x_(i+1), K - x_i)`. Suppose that it is less than `δ` for all `i = 0, ..., 2N-1`. Then after the first of these `i` with `x_i <= K - δ` all steps up to `x_(2N)` are less than `δ`. So `h_N - h_0 >= N(K-δ)` or `h_(2N) - h_N <= Nδ`. Each differs from `uN` by at least `Nd/2`. By Numbers this has probability at most `1/2`, if `N` is large. All places are alike, so the mean raise is at least `δ/(4N)`. ∎

### Step A4. Over a straight piece, rings are felt only on a strip

*Suppose that `f` is not strictly concave on `[0,K]`.* Then it is affine on some `[a,b]` with `0 < a < b < K`; let `V` be its slope there. Let `e_t = m_t - t f`. On `[a,b]` it is concave, and `0 <= e_t <= M = C T^(1/2+η)` for `t <= T`. So on an interval `J` inside `(a,b)` all its slopes are between `-CM` and `CM`.

Let `u-λ, u, u+λ` be in `J`. Start with the slope `u`. Let `p_y(s)` be the mean of `D_y(P_(T-s) h_z)` at `h(s)`. Let `q_t` be the slope of `e_t` between `u-λ` and `u`, `q_t^+` the one between `u` and `u+λ`, and

`w = q_T - q_T^+ >= 0`,  `D = (y-z) - (T-s)V - (q_T - q_s)`,  `ρ = max(D, -D-w)`.

**(A5)** *If `ρ >= C/λ`, then `p_y(s) <= C_r A_r / (λρ)^r`, where `A_r` bounds the centred moments of order `r` of the heights at times up to `T` for the slopes `u-λ, u, u+λ`.*
*Proof.* Start `e^-` and `e^+` with the slopes `u-λ` and `u+λ` and the same rings. By (d) `e^-` always has fewer particles than `h`, and `e^+` has more. If a ring at `y` at the time `s` is felt at `z` at the time `T`, then by (A1) both numbers
`Δ^± = [h_z(T) - h_y(s)] - [e^±_z(T) - e^±_y(s)]`
are at least 0. Their means are, up to a constant for the box,
`E Δ^- = -λD`,  `E Δ^+ = λ( D + w - (q_s - q_s^+) ) <= λ(D + w)`,
because `e_s` is concave, too. *Only the bend at the time `T` counts; the one at the time `s` has the good sign.* So one of the two is above its mean by at least `λρ` minus a constant. ∎

**(A6) Far places.** *In every box, the sum of `p_y(s)` over `|y-z| > Z` is as small as we like, if `Z` is large, for given `T`.* For take (A1) with `e = 0`, for `y > z`: `h_z(T) >= h_y(s) >= uy`. Or with `e_i = Ki`, for `y < z`: `h_z(T) - Kz >= h_y(s) - Ky >= uy - Ky`. In both cases the clock at `z` has rung at least `min(u,K-u) |y-z|` times. ∎

### Step A5. First round: little noise

Let `u` be in an interval `J'` well inside `J`, `λ > 0` fixed, `1 <= t <= T`. For the time `t` in place of `T` we have `w <= C t^(1/2+η)`, and `A_r <= C_r t^(r/2)` by (A4). Let `k = t^(1/2+2η)`, rounded up, `X = h_0(t)`, `Y = h_k(t)`. For `Y` the number `D` is that for `X` minus `k`. So for large `t` each `y` has `ρ >= k/4` for one of the two. By (A3), (A5), (A6)

`Cov(X,Y) <= t · max_s sum_y min(p^X_y, p^Y_y) + 1 <= C t^(1+r/2) k^(1-r) + 1 <= C`  for `r >= 77`.

So by Numbers `Var X <= Var X + Var Y = Var(X-Y) + 2 Cov(X,Y) <= C k`.
**Fourth moments.** Let `X`, `Y` be centred now. `E X^4 <= E(X-Y)^4 + 4 E X^3 Y + 4 E X Y^3`. The last two are covariances of nondecreasing functions of the heights. A ring that is felt changes `X^3` by at most `3(|X|+1)^2`. So by (A3) and Hölder's inequality they are at most `C t · t · max_s sum_y min(p^X_y, p^Y_y)^(1/2) + 1`, where `p` is now the probability that the ring is felt; (A5) and (A6) hold for it as well. With `r >= 253` this is at most `C`. So

(A7) `Var h_0(t) <= C t^(1/2+2η)` and `E|h_0(t) - E h_0(t)|^4 <= C T^(1+4η)` for all `t <= T` and all slopes in `J'`. (For `t <= T^(1/2)` the second one follows from (A4).)

### Step A6. Second round: much noise

Let `λ = T^(-1/14)`. In `J'` there are `c/λ` disjoint intervals `(u-λ, u+λ)`. The slope of `e_T` falls by at most `CM` in all of them together. So one of them has `w <= CMλ = C T^(3/7+η)`. Take this `u`. By (A5) with `r = 4` and (A7), for `ℓ >= C/λ`

`sum over {y : ρ > ℓ} of p_y(s) <= C T^(1+4η) λ^(-4) ℓ^(-3)`, and this is small for `ℓ = C T^(1/3+4η/3) λ^(-4/3) = C T^(3/7+4η/3)`.

By (A2) and Step A3 the sum over all `y` is at least `c`. So at every time `s <= T` the at most `2ℓ + w + 2` places with `ρ <= ℓ` have together at least `c/2`. By (A3) for `F = G = h_0`, and by the inequality of Cauchy and Schwarz twice,

`Var h_0(T) >= ∫_0^T sum_y p_y(s)^2 ds >= T (c/2)^2 / (2ℓ + w + 2) >= c T^(4/7-2η)`.

But by (A7) `Var h_0(T) <= C T^(1/2+2η)`. As `4/7 - 2η > 1/2 + 2η`, this is false for large `T`. **So `f` is strictly concave on `[0,K]`.** ∎

# Part B. How much it bends, and how much the current fluctuates

*This proves all three parts, the first sentence once more. The letters and the numbers of the formulas begin anew.*

*Words in Part B.* "Tiny": smaller than every power of `T`. A *ring* `(i,s)`: the clock of the bond between `i` and `i+1` rings at the time `s`. All profiles use the same rings. `ε > 0` is small and may change from line to line. `C` is uniform for densities in a compact subset of `(0,K)`, which may grow a little from line to line. Places farther than `CT` from a bond do not matter for it up to the time `T`, up to a tiny probability.

## Step 1. Heights

Let `h_i - h_(i-1)` be the number of particles at `i`, the *step* at `i`. A ring at `i` does
(0) `h_i -> min( h_i + 1, h_(i+1), h_(i-1) + K )`.
So `h_0(T) - h_0(0) = N_T`. If `h <= h'`, then this stays so, and constants can be added. Two evenly spread starts of the density `u` near the same line give heights that differ by a constant at most, for ever. Let `m_T(u) = E h_0(T)` from such a start near the line `ui`; another start changes it by a constant.

*Concave.* By (0) and induction over the rings, `h_0(T)` is the minimum over `y` of `h_y(0) + L(y)`, where `L(y)` depends on the rings only: it is the least price of a path from `(0,T)` back to `(y,0)` that at a ring of its place `i` stays for the price 1, or goes to `i+1` for 0, or to `i-1` for `K`. The minimum over `y` of `uy + L(y)` is a concave function of `u`. So `m_T(u)` is within a constant of a concave function of `u`.

*Numbers.* (0) is a rule of [N] with `R = 1`: `g(a,b,c) = max(b, min(b+1, c, a+K))` is nondecreasing, commutes with constants, and lies between `b` and `c` for `a <= b <= c`. So by [N], "Other starts", from an evenly spread start of the density `u`,
(1) `|h_(i+k)(t) - h_i(t) - uk| <= T^ε (k^(1/2) + 1)` *for all* `|i|, k <= T^2` *and `t <= T`, up to a tiny probability, and all moments of the left side are at most* `C T^ε (k^(1/2)+1)` *to the same power. For fixed `k` there is a bound for the moments that does not depend on `t`.*

*Flux.* The rings of one unit of time change `h_0(T)` by at most `C log T`, up to a tiny probability. So `|h_0(T) - m_T(u)| <= T^(1/2+ε)` up to a tiny probability. By (1) and order `|m_(S+T) - m_S - m_T| <= C(S+T)^(1/2+ε)`. So `m_T(u)/T` converges, and the limit is the flux `f(u)`. It is concave, and `|h_0(T) - Tf(u)| <= C T^(1/2+ε)` up to a tiny probability.

*Ordered starts.* If `g_i = floor(ui)` and `u' < u`, then `e_i = floor((u'/u) g_i)` is evenly spread of the density `u'`, and each step of `e` is at most that of `g`. For `u' > u` do the same with the free room `Ki - g_i`. In this way one gets starts for a few densities at once, ordered step by step.

## Step 2. Extra particles are sorted and stay sorted

*Order.* Write `e <= g` *in steps* if every step of `e` is at most that of `g`. This is kept: if only `g` moves a particle from `i+1` to `i`, then `e` has none at `i+1` (`e` has room at `i`, as `g` has). If only `e` moves one, then `g` is full at `i`.
So the *extra particles*, those of `g` that are not in `e`, move like this: in the first case one of them goes from `i+1` to `i`, in the second case one goes from `i` to `i+1`.

*Two kinds.* Let `e <= m <= g` in steps. Call the extra particles of `m` against `e` *red*, those of `g` against `m` *blue*. **If no red one is to the right of a blue one, this stays so.** A ring at `i`:
* Only `g` moves, of `e` and `g`. `e` has none at `i+1`. `m` moves exactly if there is a red one at `i+1`. If so, a red one goes left. If not, a blue one goes from `i+1` to `i`; as it was at `i+1`, no red one was to the right of `i+1`, and there is none at `i+1`.
* Only `e` moves. `g` is full at `i`. `m` moves exactly if it has room at `i`, that is if there is a blue one at `i`. If so, a blue one goes right. If not, a red one goes from `i` to `i+1`; as it was at `i`, no blue one was to the left of `i`, and there is none at `i`.
* Both move. Then `m` does, too, and no extra particle moves.
* Neither moves, but `m` does. Then `e` has none at `i+1` and `g` is full at `i`; so there are a red one at `i+1` and a blue one at `i`. This is excluded.

*One extra particle in two rows.* Let `l <= h` in steps, let `h` have room at `y` (then `l` has, too), and let `l'`, `h'` have one more particle than `l`, `h`, at `y`. Follow the extra particle `x` in `(l,l')` and `x'` in `(h,h')`. **Then `x <= x'` at all times.**
*Proof.* We may assume that `l` and `h` differ at finitely many places only. Consider the extra particles of `h'` against `l`. In `l <= l' <= h'` the particle `x` is the only red one; in `l <= h <= h'` the particle `x'` is the only blue one. Let `n` be the number of extra particles to the left of `x` (not at the same place), and `n'` the number of those at `x'` or to the left of it, itself included. At the start `n' >= n + 1`. Now `n` never increases: by the list, if an extra particle goes left from the place of `x`, it is `x`; if one goes right from there, it is `x` only if `x` is alone there; and in the last case of the list `x` goes left while the others stay. In the same way `n'` never decreases. If `x' < x`, then `n' <= n`, a contradiction. ∎

## Step 3. The scale of the bend, and how far an extra particle strays

Fix `u`, and let `λ = λ_T(u)`. As `μ(u,·)` is nondecreasing, `T λ'^2 μ(u,λ') <= 1` for all `λ' < λ`.
(a) `λ_t(u) >= λ` for `t <= T`, and `λ_(2T)(u) >= λ/2^(1/2)`, since `2T λ'^2 μ(u,λ') <= T (2^(1/2)λ')^2 μ(u, 2^(1/2)λ')`.
(b) *Neighbours are not worse:* if `|u'-u| <= λ/2` and `t <= T`, then `λ_t(u') >= λ/2`. For `λ' < λ/2` the interval of `u', λ'` lies in that of `u, λ''` with `λ'' = λ' + |u'-u| < λ`, so `t λ'^2 μ(u',λ') <= T λ''^2 μ(u,λ'') <= 1`. (And `λ/2 <= min(u,K-u)/4 <= min(u',K-u')/2`.)
(c) *One velocity:* let `V` be the right derivative of `f` at `u`. All slopes of `f` between `u-λ/2` and `u+λ/2` differ from `V` by at most `μ(u,λ/2) <= 4/(Tλ^2)`.
(d) `f'` is bounded on compact sets, so `Tλ^2 >= c`.

For `0 <= γ <= 1/2` let `S_γ(T,u) = λ^(-1) (1 + Tλ^2)^γ`, and let `H(γ)` be the statement: `E|h_0(T) - T f(u)|^r <= C T^ε S_γ(T,u)^r` for all `r, ε`, all `T >= 1`, uniformly on compact sets. By Step 1 `H(1/2)` is true, as `S_(1/2) >= T^(1/2)`. From (a), (b): *if `|u'-u| <= λ/2` and `t <= T`, then `S_γ(t,u') <= 4 S_γ(T,u)`,* since `S_γ(t,u') <= λ_t(u')^(-1) + t^γ λ_t(u')^(2γ-1)` and `2γ-1 <= 0`.

We show that **`H(γ)` implies `H(γ/2)`**. Then after `n` rounds the factor `(1+Tλ^2)^γ` is at most `C T^γ` with `γ = 2^(-n-1)`, and this is the first sentence of part 2. Let `H(γ)` be true, and

`ℓ = T^(4ε) λ^(-2) (1 + Tλ^2)^γ`, so `λℓ = T^(4ε) S_γ(T,u) >= c T^(4ε)`.

*Straying.* Let `|u_0 - u| <= λ/4`, and let `h` start evenly spread with the density `u_0`. At the time `s <= T` change `h_s` in a bounded number of steps to `g`, and let `g'` be `g` with one more particle, at `y`. Follow this extra particle `x`. Let `z` be a place and `D = y - z - V(T-s)`.
**(A)** *If `D >= ℓ/2`, then `x` ends at or left of `z` with tiny probability only.* **(B)** *If `D <= -ℓ/2`, then `x` ends at or right of `z` with tiny probability only.*

*Proof of (A).* Let `e` start evenly spread with the density `u_0 - λ/4`, below `h` in steps. At the time `s` take away boundedly many particles, so that `e <= g` in steps. Let `l` have the steps of `g` left of `y` and those of `e` from `y` on, `l'` one more particle at `y`. Then `l <= g` in steps, and by Step 2 it is enough that the extra particle of `l'` ends at or left of `z` with tiny probability only. In `e <= l <= l'` it is the only blue one, at `y`, and all red ones are to its left. This stays so. If it ends at or left of `z`, then `l` and `e` have the same steps right of `z`. Take equal heights at `(y,s)`. Then `l = e` in height far to the right, for ever, so `l_z(T) = e_z(T)`. And `l_s <= g_s + K` in height, so `l_z(T) <= g_z(T) + K`. As changed steps cost a constant only,
`[h_z(T) - h_y(s)] - [e_z(T) - e_y(s)] >= -C`.
But `H(γ)` for the densities `u_0`, `u_0 - λ/4` and the times `s`, `T` says that the left side is, up to an error of `T^(2ε) S_γ(T,u) = T^(-2ε) λℓ` and a tiny probability,
`-(λ/4)(y-z) + (T-s)( f(u_0) - f(u_0-λ/4) ) <= -(λ/4) D + (λ/4) · 4/λ^2 <= -(λ/4)(ℓ/2 - ℓ/4) = -λℓ/16`
for large `T`, a contradiction.

*Proof of (B).* Let `e` start with the density `u_0 + λ/4`, above `h` in steps, and at the time `s` add boundedly many particles, so that `g' <= e` in steps. Let `l` have the steps of `e` left of `y` and those of `g` from `y` on, `l'` one more particle at `y`. Now `g <= l` in steps, so by Step 2 it is enough to follow the extra particle of `l'`. In `l <= l' <= e` it is the only red one, at `y`, and no blue one is to its left. This stays so. If it ends at or right of `z`, then `l` and `e` have the same steps left of `z`. Take equal heights at `(y-1,s)`. Then `l = e` in height far to the left, so `l_(z-1)(T) = e_(z-1)(T)`. And `l_s <= g_s` in height. So `[e_z(T) - e_y(s)] - [h_z(T) - h_y(s)] <= C`. But up to the same error the left side is
`(λ/4)(z-y) + (T-s)( f(u_0+λ/4) - f(u_0) ) >= (λ/4)|D| - (λ/4) · 4/λ^2 >= λℓ/16`. ∎

## Step 4. One round

*One ring.* A ring at `(i,s)` that does something moves one particle from `i+1` to `i`. Let `g` be the profile without this particle. Before and after the ring we have `g` with one more particle at `i+1` or at `i`. With heights equal far to the left, `h_z(T)` is `g_z(T)`, plus 1 if the extra particle ends at or left of `z`. So the ring has no effect on `h_z(T)` if both extra particles end on the same side of `z`. By (A) and (B) with `u_0 = u` this is so up to a tiny probability, if `i` is farther than `ℓ` from `z + V(T-s)`.

*Far heights are independent.* Exchange all rings farther than `ℓ` from the line `z + V(T-s)` for fresh ones, each at its own random moment `θ` in `[0,1]`. At every `θ` the rings are a Poisson process with the right law. By Mecke's formula the mean number of exchanges that change `h_z(T)` is at most `C T^2` times a tiny number. So up to a tiny probability `h_z(T)` depends only on the rings within `ℓ` of its line and on fresh ones. Do the same for the place `z + k`, `k = 3ℓ` rounded up, with a second set of fresh rings. (`k <= T^2`, so (1) may be used for it.) The two strips are disjoint. So up to a tiny probability the two heights are equal to independent variables. For independent `X, Y` one has `E|X - EX|^r <= E|X - Y - E(X-Y)|^r`, `r >= 1`. So by (1)
(2) `E|h_0(T) - m_T(u)|^r <= C T^ε ℓ^(r/2)`.

*The mean:* `|m_(2T)(u) - 2 m_T(u)| <= C T^ε ℓ^(1/2)`. Let `z'` be the integer next to `VT`, and `M` an integer next to `C T^ε ℓ^(1/2)`. At the time `T` take fresh evenly spread starts `e^- <= g <= e^+`, ordered in steps, of densities `u - λ/4`, `u`, `u + λ/4`. Let `k` have the height `h_(z')(T) + M` at `z'`, the steps of `g` within `ℓ` of `z'`, those of `e^+` farther right and those of `e^-` farther left.
*`h(T) <= k` on all places that matter, up to a tiny probability.* At the distance `r` from `z'` the profile `h(T)` is above its line by at most `T^ε(r^(1/2)+1)`. For `r > ℓ` this is at most `M/2 + T^ε ℓ^(-1/2)(r-ℓ)`, and `k` is above the line by at least `M - C + (λ/4)(r-ℓ)`. And `T^ε ℓ^(-1/2) <= T^(-ε) λ`.
*The other steps are not felt at 0.* Go from `g` to `k` particle by particle. All profiles on the way have the height of `k` at `z'`, and lie between `e^-` and `e^+` in steps. So each particle can be compared by itself with one row of fixed density. A particle added at `y > z' + ℓ` is an extra particle; with heights equal far to the left it changes the height at 0 only if it ends at or left of 0. By Step 2 it stays at or right of the extra particle that starts at `y` in the row `e^-`. By (A) with `u_0 = u - λ/4` that one ends at or left of 0 with tiny probability only. A particle taken away at `y <= z' - ℓ`: with heights equal far to the right this changes the height at 0 only if the particle, as an extra one, ends right of 0. By Step 2 it stays at or left of the extra particle at `y` between `e^+` without one particle at `y` and `e^+`. By (B), for this row and with `z = 1`, that one ends right of 0 with tiny probability only.
So up to a tiny probability `h_0(2T) <= h_(z')(T) + M +` (growth of `g` from the height at `z'` at the time `T` to the height at 0 at the time `2T`). Take means: `m_(2T) <= 2 m_T + M + C`. The lower bound is the same with `e^+` and `e^-` exchanged and `-M`.

*All later times.* Let `T_n = 2^n T`, `λ_n = λ_(T_n)(u) >= 2^(-n/2) λ`. The bound for the mean holds at every `T_n`. Its size is at most
`T_n^(3ε) ( λ_n^(-1) + T_n^(γ/2) λ_n^(γ-1) ) <= 2^(n/2 + 3εn) T^(3ε) · 2 S_(γ/2)(T,u)`.
So `|m_T - T f(u)| <= sum over n of 2^(-n-1) |m_(2T_n) - 2m_(T_n)| <= C T^(3ε) S_(γ/2)(T,u)`. As `ℓ^(1/2) <= 2 T^(2ε) S_(γ/2)(T,u)`, this and (2) are `H(γ/2)`. ∎

*Almost every density.* The monotone function `f'` has a derivative at almost every `u`. There `μ(u,λ') <= κλ'` for all `λ'`, so `λ_T(u) >= c T^(-1/3)`. This proves part 2.

## Step 5. A strip makes noise

Let `F_i = h_i(T)`, and `D_x F_i` its change if the ring `x` is added; `0 <= D_x F_i <= 1`, by order.
*The influences add up to `cT`.* If all clocks run at rate `1+θ`, then `F_i` has the law of `h_i((1+θ)T)`. So the integral of `E D_x F_i` over all rings `x` is `T r_i`, where `r_i` is the probability that at the time `T` a ring at `i` would do something, that is, that there is a particle at `i+1` and room at `i`. If none of the bonds `i = 0, ..., 2n-1` could move a particle, then right of the first place in `[0,2n-1]` that is not full all places up to `2n` would be empty. So one of the two halves of `[1,2n]` would be completely full or completely empty, up to one place. By (1) with fixed `n`, large enough, this has probability at most `1/2`. So `r_0 + ... + r_(2n-1) >= 1/2`, and one of these `i`, which may depend on `T`, has `r_i >= 1/(4n)`.
*They live on a strip.* By part 2 one can take `γ` as close to 0 as one likes in Step 4. So outside of the strip `S` of half width `ℓ = T^ε λ^(-2)` around the line of `i` the integral of `E D_x F_i` is tiny.
*The height knows how many rings the strip has.* Let `N` be the number of rings in `S`. By Mecke's formula `E[N F_i]` is the integral over `S` of `E[F_i + D_x F_i]`. So the covariance of `F_i` and `N` is the integral of `E D_x F_i` over `S`. And `Var N = |S| <= 3ℓT`. By Cauchy and Schwarz
`T/(4n) -` tiny `<= Cov(F_i, N) <= (Var F_i)^(1/2) (3ℓT)^(1/2)`.
So `Var h_i(T) >= cT/ℓ`. By (1) for bounded distances `Var h_0(T) >= c T^(1-ε) λ^2 - C`. This is part 3. ∎

## Step 6. The flux bends

By parts 2 and 3, `c T^(1-ε) λ^2 <= C T^ε λ^(-2)` (the constant is covered, as `λ` is bounded). So
(3) `λ_T(u) <= C T^(-1/4+ε)`, uniformly on compact sets.
Let `λ > 0` be small, at most `min(u, K-u)/2`, so that it is allowed in the definition of `λ_T(u)`. If `μ(u,λ) > 0`, let `T = 1/(λ^2 μ(u,λ))`; it is at least 1. Then `λ <= λ_T(u) <= C T^(-1/4+ε)`, so `T <= C λ^(-4-ε)`, and `μ(u,λ) = 1/(Tλ^2) >= c λ^(2+ε)`. If `μ(u,λ) = 0`, then `λ <= λ_T(u)` for every `T`, against (3). This is part 1 on compact sets. So `f` has no straight piece in `(0,K)`. This was shown for every density, not only for almost every one: (3) is uniform on compact sets. And `f` is continuous at 0 and `K`, as `0 <= f(ρ) <= min(ρ, K-ρ)`. A continuous concave function on `[0,K]` without a straight piece is strictly concave. ∎
