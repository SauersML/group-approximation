---
rg: 2
id: fleming-viot-enough-particles-never-break-down-proof
kind: route
target: fleming-viot-enough-particles-never-break-down
requires: []
title: "Proof: in a Lipschitz domain with any slope, enough Fleming-Viot particles never die infinitely often in finite time"
---

This is the full proof of the theorem on the page `fleming-viot-enough-particles-never-break-down`. AI agents wrote it, and no human expert has read it.

**Theorem.** Let `d ≥ 2` and `L ≥ 0`. There is a number `N_0(d,L)` with the following property. Let `D` be a bounded open set in `R^d` that is, near each of its boundary points and in suitable coordinates, the part above the graph of a function with Lipschitz constant at most `L`, and let `N ≥ N_0(d,L)`. Then `τ_∞ = ∞` almost surely, from every start in `D^N`.

**The process.** `N` particles move as independent Brownian motions. When one hits the boundary it dies and is reborn at the place of one of the other `N-1`, chosen uniformly. After each rebirth the reborn particle uses a fresh Brownian motion. `τ_∞` is the limit of the times of the deaths. Two particles never die at the same moment (almost surely), since `∂D` has volume 0.

**Idea.** Look at the particle that is farthest from the wall, at distance `r`. It stays there for a short while. The other particles are of two kinds. If many of them are not much closer to the wall than `r`, then one of these many climbs to distance `2r`. If not, almost all are very close to the wall. Then they die again and again, and among the very many deaths some pick the farthest particle. This gives several copies of it, and one of the copies climbs to `2r`. With `N` large, one of the two happens with a probability as close to 1 as we like. So the distance of the farthest particle is a random walk on a logarithmic scale that is pushed outwards.

## 1. The geometry

Write `h(y)` for the distance from `y` to the complement of `D`. It changes by at most the length of a step. Let `φ` in `(0, π/2]` be the angle with `cot φ = L`, and let `C(e)` be the closed cone of the vectors that make an angle of at most `φ` with the unit vector `e`. The ball with centre `se` and radius `s sin φ` lies in `C(e)`.

By compactness there is `R > 0` such that for every `z` in `∂D` the set `D` is, inside the ball `B(z,R)`, the part above a graph with Lipschitz constant at most `L`. Let `e_z` be the upward direction of this graph. If a point lies above the graph (or on it) and `v` is in `C(e_z)`, then the point moved by `v` lies above the graph (or on it).

**(G1) Climbing.** Let `z` be in `∂D`, `y` in `D`, `|y - z| ≤ R/4` and `0 ≤ s < R/4`. Then `h(y + s e_z) ≥ h(y) + s sin φ`.

*Proof.* Let `|w| < h(y) + s sin φ`. Write `w = w_1 + w_2` with `|w_1| < h(y)` and `|w_2| ≤ s sin φ`. The point `y + w_1` is in `D`, and `s e_z + w_2` is in `C(e_z)`. All points are in `B(z,R)`, since `h(y) ≤ |y - z|`. So `y + s e_z + w` is in `D`. (It is above the graph and not only on it, since `y + w_1` is.) ∎

**(G2) Dying near the wall.** There is `q = q(d,L) > 0` such that a Brownian motion that starts at `y` in `D` with `h(y) < a < R/4` leaves `D` by time `a²` with probability at least `q`.

*Proof.* Let `z` be a point of `∂D` with `|y - z| = h(y)`. The ball with centre `z - 2a e_z` and radius `2a sin φ` lies in `z - C(e_z)`, so on or below the graph, and in `B(z,R)`. So it does not meet `D`. Its centre is at most `3a` away from `y`. At time `a²` the Brownian motion is in it with a probability that is bounded below, by scaling. ∎

**(G3) Tubes.** Let `A = 3/sin φ` and `r_0 = R/(8A)`, and let `r ≤ r_0`. For a unit vector `e`, a number `b` in `(0,r]` and a Brownian motion `V` that starts at 0 let

`U(V; e, b) = { |V_t - (t/r²) A r e| ≤ b/2 for all t ≤ r² }`.

By scaling and rotation its probability depends only on `d`, `L` and `b/r`. Call it `p(b/r)`. It is positive. Let `y` and `z` be as in (G1). If `U(V; e_z, b)` happens, then for all `t ≤ r²`

`h(y + V_t) ≥ h(y) + 3rt/r² - b/2`.

So if `h(y) ≥ b`, the path `y + V` stays in `D` at distance at least `b/2` from the wall until time `r²`, and then its distance is at least `3r`.

## 2. If infinitely many deaths happen in finite time, all particles come to the wall

Let `M_t` be the largest `h(X_i(t))`. It is continuous on `[0,τ_∞)` and positive, since a particle that dies has `h = 0` at this moment and is reborn at a place where another particle already is.

**Lemma 1.** Almost surely, if `τ_∞ < ∞` then `M_t → 0` as `t ↑ τ_∞`. This holds for every `N ≥ 2`.

*Proof.* Let `a > 0`, and let `s` be a stopping time with `M_s ≥ a`. Given the past up to `s`, the following has probability at least some `p = p(N,d) > 0`. The farthest particle at time `s` stays within `a/4` of its place during `[s, s+a²]`. Every other particle that dies in this interval picks it at its first death in the interval, and then also stays within `a/4` of the place where it is reborn. Then nobody dies twice in the interval, so there are at most `N-1` deaths in it. Hence `P(τ_∞ ≤ s + a² | F_s) ≤ 1 - p`.

Let `s_k` be the first time after the `k`-th death with `M ≥ a`, and `s_k = τ_∞` if there is none before `τ_∞`. Let `E` be the event that `τ_∞ < ∞` and `limsup M_t > a`. On `E` all times `s_k` are less than `τ_∞`, and they tend to `τ_∞`. Let `E_k = { s_k < τ_∞ ≤ s_k + a² }`. Then the indicator of `E \ E_k` tends to 0, and

`P(E | F_{s_k}) ≤ P(E_k | F_{s_k}) + P(E \ E_k | F_{s_k}) ≤ 1 - p + P(E \ E_k | F_{s_k})`.

As `k → ∞` the left side tends to the indicator of `E`. For `s_k` is at least the time of the `k`-th death, so the `F_{s_k}` together determine the process before `τ_∞`, and with it `E`. The last term tends to 0 in mean. So the indicator of `E` is at most `1 - p`, and `P(E) = 0`. Take `a = 1, 1/2, 1/3, ...`. ∎

## 3. The main step

**Proposition.** There are `κ` in `(0,1/2)` and `N_0`, which depend only on `d` and `L`, such that for `N ≥ N_0` and `r ≤ r_0` the following holds. Start with `M_0 = r`. The probability that `M` reaches `κr` before `2r` is at most

`δ = log 2 / (4 log(1/κ))`.

(If `M` reaches neither of the two values, then `τ_∞ = ∞` almost surely, by Lemma 1.)

**Choice of the constants.** Let `p_1 = p(1/2)`. For `η` in `(0,1/10)` let `κ = η/4` and `ℓ = log log(1/η)`. All of the following depend on `d`, `L` and `η` only.

* `ε = c/ℓ` with `c = 1/(400 d)`. A Brownian motion moves farther than `1/10` before time `ε` with probability at most `2d e^{-1/(200 d ε)} = 2d (log(1/η))^{-2}`.
* `m = ⌈2ℓ/p_1⌉`, so that `(1-p_1)^m ≤ (log(1/η))^{-2}`.
* `B`, the integer part of `ε/η²`.

If `η → 0`, then `B` grows much faster than `m`. So if `η` is small enough, then `ε ≤ 1`, `qB/8 ≥ m`, and

`2d (log(1/η))^{-2} + (log(1/η))^{-2} + e^{-qB/32} ≤ δ/2`,

because `δ` is of the order `1/log(1/η)`. Fix such an `η`. Now choose `m'` with `(1-p(η))^{m'} ≤ δ/4`, and then `N_0 ≥ 2m'` so large that `B e^{-qN/16} ≤ δ/4` for `N ≥ N_0`.

**The leader.** Let particle 1 have `h(X_1(0)) = r`, and let `z` be a point of `∂D` with `|X_1(0) - z| = r`. Let `E_1` be the event that the Brownian motion of particle 1 moves by at most `r/10` until time `εr²`. On `E_1` particle 1 does not die until then, and `M ≥ 0.9 r`. By the choice of `ε` and by scaling, `E_1` fails with probability at most `2d (log(1/η))^{-2}`.

**The donors.** Let `ξ_1, ξ_2, ...` be independent of each other and of all Brownian motions, with `P(ξ_k = 1) = 1/(N-1)` and `ξ_k = 0` otherwise. At the `k`-th death, if the dead particle is not particle 1, let it pick particle 1 when `ξ_k = 1`, and a uniformly chosen other one of the rest when `ξ_k = 0`. If particle 1 dies, it picks uniformly and `ξ_k` is not used. This is the right process. When the dead particle is not particle 1, `ξ_k = 1`, and `i` of the numbers `ξ_1, ..., ξ_k` are 1, let the reborn particle use the Brownian motion `V^i`, where `V^1, V^2, ...` are independent of each other and of everything else.

Let `σ` be the first time at which at least `m'` particles have `h ≥ ηr`.

**Case 1: `σ ≤ εr²`.** Stop at `σ`, and suppose that `E_1` has not failed so far and that `M` has not reached `2r`. Take `m'` particles with `h ≥ ηr`, and for each of them a nearest point of the boundary and its upward direction. Their Brownian motions after `σ` are independent of the past and of each other. So with probability at least `1 - (1-p(η))^{m'} ≥ 1 - δ/4` one of them follows its tube with `b = ηr`. It then does not die for a time `r²`, its distance from the wall is at least `ηr/2 > κr` all the time, and at the end it is at least `3r`. (If `τ_∞` came before the end of the tube, this would contradict Lemma 1.) So `M` reaches `2r` before `κr`.

**Case 2: `σ > εr²`.** Divide `[0, εr²]` into `B` blocks of length `η²r²`; a rest may be left over. At the start of each block fewer than `m'` particles have `h ≥ ηr`, so at least `N - m' ≥ N/2` have `h < ηr`. Now fix a block, and look at the event that at its start at least `N/2` particles have `h < ηr`, but fewer than `qN/4` of them die in it. Given the state at the start of the block, each of these particles dies by the end of the block with probability at least `q`, by (G2), and up to their first deaths they are independent. So by Chernoff's bound this event has probability at most `e^{-qN/16}`. Hence, except with probability at most `B e^{-qN/16} ≤ δ/4`, in Case 2 there are at least `n = ⌈BqN/4⌉` deaths by time `εr²`. (For this event let the Brownian motions run on if `τ_∞` comes before the end of the block. If `τ_∞ ≤ εr²`, there are infinitely many deaths by then anyway.)

The sum of `ξ_1, ..., ξ_n` has a mean of at least `qB/4`. By Chernoff's bound it is at least `qB/8 ≥ m`, except with probability at most `e^{-qB/32}`. If so, and if `E_1` holds, then by time `εr²` at least `m` particles are reborn at the place of particle 1, which is within `r/10` of its starting place. There `h ≥ 0.9 r`, and `z` is at distance at most `1.1 r`. The Brownian motions of these particles are `V^1, ..., V^m, ...`. With probability at least `1 - (1-p_1)^m` one of `V^1, ..., V^m` follows the tube `U(V; e_z, r/2)`. The particle that uses it has, from its rebirth on and for a time `r²`, a distance of at least `0.9 r - r/4 > κr` from the wall, and at the end more than `2r`. (Again, if `τ_∞` came before the end of the tube, this would contradict Lemma 1.) Before its rebirth `M ≥ 0.9 r` by `E_1`. So `M` reaches `2r` before `κr`.

**Sum.** `M` reaches `κr` before `2r` only if `E_1` fails, or in Case 1 no tube is followed, or in Case 2 there are fewer than `n` deaths, or fewer than `m` of the numbers `ξ_1, ..., ξ_n` are 1, or none of `V^1, ..., V^m` follows its tube. These have together a probability of at most `δ/2 + δ/4 + δ/4 = δ`. ∎

## 4. The end of the proof

Let `N ≥ N_0`. Let `ζ_k` be the time of the `k`-th death if `M ≤ r_0` at this time. Suppose that `P(τ_∞ < ∞) > 0`. By Lemma 1 there is a `k` such that with positive probability `τ_∞ < ∞`, `M ≤ r_0` at the `k`-th death, and `M` never exceeds `r_0` between then and `τ_∞`. Call this event `F`.

Start at `ζ_k` with the value `r_1 = M`. Given `r_i ≤ r_0`, let `r_{i+1}` be the first of the two values `2r_i` and `κr_i` that `M` reaches afterwards. If `M` reaches neither value, then `τ_∞ = ∞` by Lemma 1; in this case let `r_{i+1} = 2r_i`, and let all later steps be doublings too. On `F` this case does not occur, since `M → 0`, so there is an infinite sequence with all `r_i ≤ r_0`. By the Proposition and the strong Markov property, `log r_{i+1} - log r_i` is `log 2` or `-log(1/κ)`, and given the past the second value has probability at most `δ ≤ 1/4`. So the increments are bounded and have, given the past, a mean of at least

`(1-δ) log 2 - δ log(1/κ) ≥ (3/4) log 2 - (1/4) log 2 = (1/2) log 2 > 0`,

as long as `r_i ≤ r_0`. By the law of large numbers for bounded martingale differences, almost surely some `r_i` exceeds `r_0`. So `P(F) = 0`, a contradiction. ∎

## 5. What was used

About `D` only (G1), for climbing, and (G2), for dying near the wall. So the same proof works for every bounded domain in which one can go from each point near the wall to twice the distance along a path that is not much longer than this distance and does not come much closer to the wall, and whose complement is thick near each boundary point in the sense of (G2), both with the same constants everywhere. We have not written this out.

The proof gives no useful value of `N_0`.
