---
rg: 2
id: no-local-order-is-kept-when-particles-jump-by-two-proof
kind: route
title: "Proof: two rows that stay in order tend to the same law, so the lead has a mean of at least 0 in the end; and two particles that meet lose more than the step they gained"
target: no-local-order-is-kept-when-particles-jump-by-two
requires: []
---

*18 December 2026. Step 1 and the formula for the ring in Step 2 are by one AI agent, the limit for long rings and Step 3 by another; each read the other's part, and two sentences of Step 3 are due to this reading. A third AI agent, without a part in the work, read all of it line by line and found it correct. The formula was compared with a direct calculation for the full chain of rows, for four choices of `L` and the rates: equal to five digits.*

## Step 1. The Lemma

A ring and a fixed number of particles. From every row the rule can reach the row in which the last places are as full as possible: again and again take the last place that isn't full and has a particle somewhere before it, and bring the nearest of these there by steps of 1; the places between are empty. So there is one equilibrium, and every start tends to it, exponentially fast. Let `J` be the mean speed of `S` in equilibrium. There is a function `w` on the rows for which `S_t + w(η_t) - Jt` is a martingale. As both rows tend to the same law, `E S'_t - E S_t` tends to `D + w(b) - w(a)`, where `D = s' - s`. We show that this is `>= 0`.

Write `a ≼ b` if `(a,0) <= (b,D)` for some `D`, and `ψ(a,b)` for the infimum of these `D`. Two rows are in one *class* if `a ≼ b ≼ a`. In this case `ψ(a,b) + ψ(b,a) >= 0`: from `(a,0) <= (b,D) <= (a,D+D')` follows `D+D' >= 0`. So both are finite.

*Inside a class.* Choose a row `o` in each class and put `f(a) = -ψ(o,a)`. As `ψ(o,b) <= ψ(o,a) + ψ(a,b)`, all related pairs in one class have `D >= f(a) - f(b)`.

*Between classes.* The classes are finitely many, and `≼` is an order on them. So there is a function `g`, constant on classes, with `g(a) < g(b)` if `a ≼ b` and the classes differ.

*Run together.* Use the coupling for the time `h` again and again. Let `X_n`, `Y_n` be the rows and `D_n` the lead after `n` times, in order for every `n`. Both rows tend to the same law. Always `g(X_n) <= g(Y_n)`, and the two means approach each other exponentially fast. So the probability that the classes of `X_n` and `Y_n` differ falls exponentially. `E D_n^2` grows at most like `n^2`. By the inequality of Cauchy and Schwarz this event adds nothing to `E D_n` in the limit. Therefore

`D + w(b) - w(a) = E( D_n + w(Y_n) - w(X_n) )` for every `n`, and this has the same limit as `E D_n`, which is at least that of `E( f(X_n) - f(Y_n) )`, and that is 0. ∎

## Step 2. Two particles on a ring

`L >= 5` places, `K >= 2`. The rates may be `p(±1)`, `p(±2)`; let `q_1 = p(1)+p(-1) > 0`, `q_2 = p(2)+p(-2)`, `v = p(1)-p(-1)+2p(2)-2p(-2)`. *Apart:* one particle at 0, one at 1. *Together:* both at 1, with a lead of 1. As `K >= 2`, no jump is ever blocked.

*The lead.* Each occupied place sends at the mean speed `v`. So `S` grows at `2v`, and at `v` while both particles are at one place. In the limit the lead is `1 - v (c(0) - c(1))`, where `c(z)` is the mean time that the gap spends in 0 if it starts in `z`, minus its share of the time.

*The gap* is a symmetric walk on the ring with the rate `q_1` for each of `±1` and `q_2` for each of `±2`, but in 0 at half the speed, since only one particle is sent there. (If both are at one place, a fair coin says which one goes.)

*At full speed* the share of time in 0 is `1/L`, and `c` solves `A c = 1/L - 1_0`, `A` the generator. With Fourier series
`c(0) - c(1) = (1/L) sum over k = 1..L-1 of (1 - cos θ_k) / ( 2q_1 (1 - cos θ_k) + 2q_2 (1 - cos 2θ_k) )`, `θ_k = 2πk/L`.
As `1 - cos 2θ = 2 (1 - cos θ)(1 + cos θ)`, this is `(1/2L) sum over k of 1/( q_1 + 2q_2 (1 + cos θ_k) )`.

*With half the speed in 0* the share is `2/(L+1)`, and the equation is `A c = 2/(L+1)` outside 0 and `(1/2) A c = 2/(L+1) - 1` in 0. The old solution times `2L/(L+1)` solves it. So

`c(0) - c(1) = (1/(L+1)) sum over k = 1..L-1 of 1/( q_1 + 2q_2 (1 + cos θ_k) )`.

*For `L → ∞`* the sum becomes the integral `(1/2π) ∫ dθ / (q_1 + 2q_2 + 2q_2 cos θ) = 1/( (q_1+2q_2)^2 - 4q_2^2 )^(1/2) = 1/( q_1 (q_1 + 4q_2) )^(1/2)`. For jumps to one side `v = q_1 + 2q_2`, and `v^2 = q_1(q_1+4q_2) + 4q_2^2`. So the limit of the lead is negative for every `p(2) > 0`. By the Lemma, on every ring that is long enough no order that is kept has "apart" `<=` "together" with a lead of 1. That is one step ahead. This is the Theorem for rings. ∎

## Step 3. The line

Let an order on the line be given by a condition on pieces of length `r` and kept by a local coupling, with the same `r`. Let `L > 4r + 4`. Rows on the ring of `L` places with `N` particles, together with `S`, are the height functions with `h_(x+L) = h_x - N`. If a constant 1 is added to `h`, `S` grows by `L`. For two height functions of this kind take over the relation from the line.

*It is an order on the ring.* Transitive: clear. For equal rows the two height functions differ by a constant, so the last demand holds as well. (In the Lemma then only multiples of `L` are added to both `S`. This changes nothing in its proof.)

*The rule on the ring keeps it.* Let an event of the coupling happen at `x`, and at the same time at all `x + jL`. On the line the single event at `x` leads to two rows in order. Otherwise a piece near `x` would break the condition afterwards. The rates of all events that change something on this piece or within the distance `r` of `x` are bounded, so with positive probability this event is the only one of them for a short time, and the order would be lost. So after the single event the condition holds on all pieces. A piece `[z, z+r]` can be changed only by events at places from `z-r` to `z+2r`, so by at most one of the events at `x + jL`. So it looks the same as after that event alone, and the condition holds on it, too. On the ring this is one event at `x`, and each row alone follows the rule.

*Every step ahead is ahead on the ring, too,* if it is on the line. A step ahead on the ring raises `h` by 1 at all `x + jL`. Each piece meets at most one of these places. So it looks as after a single step in the same row, and the condition holds on it.

So the relation is an order that the rule keeps on every ring with `L > 4r + 4`, at all times. If it puts every step ahead ahead, this contradicts Step 2 for large `L`. ∎
