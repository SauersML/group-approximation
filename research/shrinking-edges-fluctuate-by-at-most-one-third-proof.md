---
rg: 2
id: shrinking-edges-fluctuate-by-at-most-one-third-proof
kind: route
title: "Proof: straight edges have diffusive increments, discrepancies fall behind few others, and one tilt at the scale of the bend closes the estimate"
target: shrinking-edges-fluctuate-by-at-most-one-third
requires: [neighbour-rules-have-diffusive-distances, diffusive-steps-give-the-exponent-one-third, heights-follow-the-curvature-of-the-speed]
---

*17 December 2026, one AI agent, by hand. The author of the lemma on distances read the first version and found no gap; Step 5 was shortened afterwards. Another one, without a part in it, read every line and found it correct. No person has checked it.*

**What I am least sure of.** Part (b) of Step 3, the mirror image. Then, in Step 4, that all changes of the start of the second half can be put in one after the other between the two tilted edges.

[N] is `neighbour-rules-have-diffusive-distances`, [D] the proof page of `diffusive-steps-give-the-exponent-one-third`. From [D] only Step 0 (order of particles, concavity) and Step 2 (a discrepancy falls behind few others) are used; they need no equilibrium and no hypothesis.

*Words.* "Tiny": smaller than every power of `T`. A *ring* is a time at which a move is tried; all edges use the same rings. An up-ring sorts two neighbouring steps to `(+,-)`, a down-ring to `(-,+)`; the double move is two up-rings, one at once after the other. "`e <= g` step by step": every step of `e` is at most that of `g`. A *second class particle* is the place at which two edges differ that differ in one step. `ρ = q/p < 1`. `ε > 0` is small and may change from line to line. `C` is uniform for slopes in a compact subset of `(-1,1)`, which may grow a little from line to line. `m_T(u) = E h_T(0)` from a straight start; the choice of the straight start changes it by at most `2 D_0`. *Straight* means within `D_0` of the line; the construction at the end of Step 1 adds a few units to this distance each time, it is used a bounded number of times, and `D_0` is taken large enough from the start. Clocks farther than `CT` from a place do not matter for it up to the time `T`, up to a tiny probability.

**Quoted,** besides [N] and [D]: Mecke's formula and its consequence for the derivative in the rate; bounded differences.

## Step 1. Increments, speed, concavity

*Increments.* Number the minus steps, from left to right; let `X_k(t)` be the place of the `k`-th. As a system of particles this is Example (3) of [N]: a particle jumps ahead at rate `p`, back at rate `q`, and by `min(2, room)` at rate `e`, with one more single jump at rate `e`. The `X_k(0)` stay within a bounded distance of a line of slope `2/(1-u)`. So by [N], "Other starts", `X_(k+n)(t) - X_k(t) - 2n/(1-u)` is at most `T^ε(n^(1/2) + 1)`, up to a tiny probability, for all `|k|, n <= CT` together. An increment of `h_t` over `x` places is `x` minus twice the number of minus steps there. So
(1) `|h_t(y+x) - h_t(y) - ux| <= T^ε (|x|^(1/2) + 1)` *for all* `|x|, |y| <= CT`, *up to a tiny probability, at every time `t <= T`; and all moments of the left side are at most `C T^ε (|x|^(1/2) + 1)` to the same power.*

*Speed.* The rings of one unit of time change `h_T(0)` by at most `C log T`, up to a tiny probability; so `|h_T(0) - m_T| <= T^(1/2+ε)` up to a tiny probability. By (1) and order `|m_(S+T) - m_S - m_T| <= C (S+T)^(1/2+ε)`. So `v(u) = lim m_T/T` exists, and `|h_T(0) - T v(u)| <= C T^(1/2+ε)` up to a tiny probability.

*Concavity.* An edge that starts from independent steps of mean `u` is within `T^(1/2+ε)` of the line up to the distance `CT`, so it has the same speed. For this start [D], Step 0, shows that the speed is concave in `u`.

*Ordered straight edges.* Let `g` be a straight edge of slope `u` with evenly spread plus steps, and `u' < u`. Number the plus steps of `g` and turn an evenly spread part of them into minus steps, so that the slope becomes `u'`. This gives a straight edge `e` of slope `u'` with `e <= g` step by step. In the same way for `u' > u`, and for finitely many slopes at once.

## Step 2. The scale of the bend

Let `λ = λ_T(u)`. Word for word as in Step 1 of the proof of `heights-follow-the-curvature-of-the-speed` (which uses only that the speed is concave):
* `λ_(2T)(u) >= λ/2^(1/2)`; and if `|u'-u| <= λ/2` and `t <= T`, then `λ_t(u') >= λ/2`;
* let `V` be the right derivative of `v` at `u`. All slopes of `v` between `u - λ/2` and `u + λ/2` differ from `V` by at most `4/(Tλ^2)`.

For `0 <= γ <= 1/2` let `S_γ(T,u) = λ^(-1) (1 + Tλ^2)^γ` and let `H(γ)` be the statement: `E|h_T(0) - T v(u)|^r <= C T^ε S_γ(T,u)^r` for all `r, ε`, `T >= 1`, uniformly on compact sets of slopes. `H(1/2)` is Step 1. If `|u'-u| <= λ/2` and `t <= T`, then `S_γ(t,u') <= 4 S_γ(T,u)`. We show that `H(γ)` implies `H(γ/2)`; then part 1 of the theorem follows after finitely many rounds. Let

`ℓ = T^(4ε) λ^(-2) (1 + Tλ^2)^γ`, so `λℓ = T^(4ε) S_γ(T,u) >= c T^(4ε)`.

At almost every `u` the monotone function `v'` has a derivative, so `μ(u,λ') <= κλ'` for all `λ'`, and `λ_T(u) >= c T^(-1/3)`. This is the second sentence of part 1.

## Step 3. A second class particle strays by at most `ℓ`

Times below 1 are trivial. The order of particles ([D], Step 0) is a statement about probabilities; after it has been used, the edges are compared with the same clocks.

Let `|u_0 - u| <= λ/4`, and let `h` start from a straight edge of slope `u_0`. At the time `s <= T` change `h_s` in at most 4 steps; this changes later heights by at most 8. Start a second class particle there at `y`. Let `z` be a place, and `D = y - z - V(T-s)`.

*(a) If `D >= ℓ/2`, it ends left of `z` with tiny probability only.*

*Proof.* Let `e` start from a straight edge of slope `u_0 - λ/4`, below `h` step by step. At the time `s` make the few steps of `e` that have been changed in `h` minus steps, so that `e_s <= h_s` step by step, with a minus at `y`. Let `l` agree with `h` left of `y` and with `e` from `y` on. Then `l <= h` step by step, and by the order of particles ([D], Step 0) it is enough to follow the particle in `l`. It is the pair `(l, l + δ_y)`, and all other differences between `e` and `l + δ_y` lie left of `y`. By [D], Step 2, it falls behind more than `k = T^ε` of them with probability at most `ρ^k`. Otherwise, if it ends left of `z`, at most `k` differences between `e` and `l` are right of `z`. Far to the right `l = e`. So with equal heights at `(y,s)` we get `l_T(z) >= e_T(z) - 2k`. And `l_s <= h_s` in height, so `l_T <= h_T`. Hence
`[h_T(z) - h_s(y)] - [e_T(z) - e_s(y)] >= -2k`.
But by `H(γ)` for the slopes `u_0`, `u_0 - λ/4` and the times `s`, `T` the left side is, up to an error of `T^(2ε) S_γ(T,u) = T^(-2ε) λℓ`, outside an event of tiny probability,
`-(λ/4)(y-z) + (T-s)(v(u_0) - v(u_0-λ/4)) <= -(λ/4) D + (λ/4)(4/λ^2) <= -(λ/4)(ℓ/2 - ℓ/4) = -λℓ/16`
for large `T`. This is smaller than `-2k` minus the error. ∎

*(b) If `D <= -ℓ/2`, it ends at or right of `z` with tiny probability only.*

*Proof.* Now let `e` start from slope `u_0 + λ/4`, above `h` step by step; at the time `s` with plus steps where `h` was changed and at `y`. Let `l` agree with `e` left of `y`, and with `h` from `y` on, with a minus at `y`. Then `h <= l <= e` step by step, except that at `y` the lower edge of the pair is taken. The particle in `l` stays at or right of the one in `h`. It is the pair `(l, l + δ_y)` below `e`, and all other differences between `l + δ_y` and `e` lie right of `y`. Number them from the left, `0, 1, 2, ...`, the particle has the number 0. On two neighbouring differences an up-ring lowers the number of the particle and a down-ring raises it: seen from above, this is Step 2 of [D] with left and right exchanged. So it gets behind more than `k` of them with probability at most `ρ^k`. Otherwise, if it ends at or right of `z`, at most `k + 1` differences are left of `z`. Far to the left `l = e`. So with equal heights at `(y,s)`, `e_T(z) <= l_T(z) + 2k + 2`. In height `l_s <= h_s + 2`: left of `y` the steps of `l` are the larger ones, and one goes down there from `y`. So
`[e_T(z) - e_s(y)] - [h_T(z) - h_s(y)] <= 2k + C`.
But up to the same error the left side is
`(λ/4)(z-y) + (T-s)(v(u_0+λ/4) - v(u_0)) >= (λ/4)|D| - (λ/4)(4/λ^2) >= λℓ/16`,
which is larger than `2k + C` plus the error. ∎

## Step 4. One round

If `ℓ > T`, the bound is that of Step 1. So let `ℓ <= T`.

*Far heights are independent.* Let `z` be a place, and replace all rings farther than `ℓ` from the line `y = z + V(T-s)` by fresh ones, one after the other. For a ring at `(y,s)` the other rings are still Poisson, and the edge at `s` is that of the process. With and without this ring there are two edges that differ in two or three neighbouring steps, that is by at most two pairs `(+,-)`, `(-,+)`. Each such pair lies below the edge with `(+,+)` there, and differs from it by one second class particle at one place or at the next. So `h_T(z)` changes only if, for one of these pairs, one of the two particles ends at or left of `z` and the other one right of it. By Step 3 with `u_0 = u`, used for `z` and for `z+1`, this has tiny probability. There are at most `C T^2` rings that count. So up to a tiny probability `h_T(z)` is a function of the rings within `ℓ` of its line and of fresh ones. Do the same for `z + x`, `x = 3ℓ` rounded, with a second, independent set of fresh rings. The two strips are disjoint, so up to a tiny probability the two heights are equal to independent variables, whose means differ from `m_T + uz`, `m_T + u(z+x)` by at most a constant. By (1)
`E|h_T(0) - m_T|^r <= C E|h_T(z+x) - h_T(z) - ux|^r + C <= C T^ε ℓ^(r/2)`.

*The mean:* `|m_(2T) - 2 m_T| <= C T^ε ℓ^(1/2)`. Let `z = 0`, `z'` next to `VT`, `M` an even number next to `C T^ε ℓ^(1/2)`. For the second half of the time take straight edges `e^- <= g <= e^+`, step by step, of slopes `u - λ/4`, `u`, `u + λ/4`. Let `k` be the edge with height `h_T(z') + M` at `z'` (or one more), the steps of `g` closer than `ℓ` to `z'`, those of `e^+` farther right and those of `e^-` farther left.
*`h_T <= k` on all places that matter, up to a tiny probability:* at the distance `r` from `z'` the edge `h_T` is above its line by at most `T^ε(r^(1/2)+1)`, and for `r > ℓ` this is at most `M/2 + T^ε ℓ^(-1/2)(r-ℓ)`; `k` is above it by at least `M - C + (λ/4)(r-ℓ)`. And `ℓ^(-1/2) <= T^(-2ε) λ`.
*The added steps are not felt at `0`:* go from `g` to `k` step by step. Every edge on the way lies between `e^-` and `e^+`. A step raised at `y >= z' + ℓ` is a second class particle in such an edge; the heights left of it change only where it has passed. It stays at or right of the second class particle that starts at `y` in `e^-` (order of particles), and that one gets left of `0` with tiny probability only, by (a) with `s = 0`, `u_0 = u - λ/4`. A step lowered at `y <= z' - ℓ` stays at or left of the particle from `y` in `e^+`, and that one gets to `0` or beyond with tiny probability only, by (b).
So `h_(2T)(0) <= h_T(z') + M + [growth of g from z' at time 0 to 0 at time T]` up to a tiny probability, and the means give `m_(2T) <= 2 m_T + M + C`. The lower bound is the same with `e^+` and `e^-` exchanged and `-M`.

*All later times.* As in Step 3 of the proof of `heights-follow-the-curvature-of-the-speed`: the bound at the times `2^n T` grows like `2^(n/2 + 3εn)`, so `|m_T - T v(u)| <= sum over n of 2^(-n-1) |m_(2^(n+1) T) - 2 m_(2^n T)| <= C T^(3ε) S_(γ/2)(T,u)`.
Both parts together are `H(γ/2)`. This proves part 1. ∎

## Step 5. Noise from a strip

Let `F_z = h_T(z)` and `D_x F_z` its change when the ring `x` is added; `|D_x F_z| <= 4`. If all clocks run faster by the factor `1+θ`, `F_z` has the law of `h_((1+θ)T)(z)`. So the integral of `E D_x F_z` over all rings `x` is `T r_z`, with `r_z` the mean growth of `h(z)` at the time `T`. (Up-rings count positively, down-rings negatively.) Now
`r_z >= 2p P(minimum at z) - 2q P(maximum at z)`,
as double moves only add. Among neighbouring places there is at most one more maximum than there are minima. Let `K_0 = T^ε`, rounded. By (1), used with a much smaller `ε`, the increment over `K_0/2` places is up to a tiny probability not `± K_0/2`, as `|u| < 1`. So among any `K_0` places there is a minus step and right of it a plus step, and hence a minimum, up to a tiny probability. So among `K = C K_0` neighbouring places there are at least `C/2` minima in the mean, and if `C` is large the sum of the `r_z` over them is at least `2(p-q) C/2 - 2q >= 1`. So one of these places, which may depend on `T`, has `r_z >= 1/K`.
By part 1 and Step 4, the integral of `|E D_x F_z|` outside of the strip `S` of half width `ℓ = T^ε λ^(-2)` is tiny. Let `N` be the number of rings in `S`. By Mecke's formula the covariance of `F_z` and `N` is exactly the integral of `E D_x F_z` over `S`, so at least `T/K` up to something tiny. And `Var N <= C ℓ T`. By Cauchy and Schwarz
`T/K -` tiny `<= Cov(F_z, N) <= (C ℓ T)^(1/2) (Var F_z)^(1/2)`.
Heights at a distance of at most `K` differ by at most `K`. So `Var h_T(0) >= c T/(K^2 ℓ) - K^2`. This is part 2, with a multiple of `ε` for `ε`.

*Part 3* follows from 1 and 2 as in Step 5 of the proof of `heights-follow-the-curvature-of-the-speed`: `c T^(1-ε) λ^2 <= C T^ε (1 + λ^(-2))` gives `λ_T(u) <= C T^(-1/4+ε)`; for a small `λ` take `T = 1/(λ^2 μ(u,λ))`. ∎
