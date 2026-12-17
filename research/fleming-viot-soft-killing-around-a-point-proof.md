---
rg: 2
id: fleming-viot-soft-killing-around-a-point-proof
kind: route
target: fleming-viot-soft-killing-around-a-point
requires: []
title: "Proof: particles that die at a rate decreasing with the distance from a point never die infinitely often in finite time"
---

This is the full proof of the statement on the page `fleming-viot-soft-killing-around-a-point`. Write `x_1, ..., x_N` for the places of the particles, `R` for the largest `|x_i|`, and `τ_∞` for the limit of the times of the deaths. A Brownian motion in `R^d`, `d ≥ 2`, does not hit 0, so all `|x_i|` are positive before `τ_∞`.

**1. The cloud is not drawn to the point.** Let `Ψ(x) = log|x|` for `d = 2` and `Ψ(x) = -|x|^{2-d}` for `d ≥ 3`. It is harmonic away from 0, so between deaths `S = Σ_i Ψ(x_i)` is a local martingale. If particle `i` dies, `S` changes on average by `(1/(N-1)) Σ_{j≠i} (Ψ(x_j) - Ψ(x_i))`. So by the deaths `S` drifts at the rate

`(1/(N-1)) Σ_{i<j} (K(|x_i|) - K(|x_j|)) (Ψ(x_j) - Ψ(x_i)) ≥ 0`,

because `K` does not increase and `Ψ` increases with `|x|`. A rebirth never raises `R`, so `R` has no upward jumps. Let `c > 0`. Until `R` reaches `c`, `S` is a local submartingale that is bounded above, by `N` times the value of `Ψ` at distance `c`. So it converges almost surely to a finite limit. If all particles tended to 0 at the time `τ_∞ < ∞`, then `R` would have been bounded up to then, so there would be a whole number `c` that it has not reached. But `S` would tend to `-∞`, since `Ψ(x) → -∞` as `x → 0`. So almost surely this does not happen.

**2. If the cloud stays away from the point, deaths do not pile up.** Let `ε > 0`. There are `h(ε) > 0` and `p(ε) > 0`, which depend also on `N`, `d` and `K`, with the following property. If `R ≥ ε` at some stopping time, then with probability at least `p(ε)`, whatever the past, there are at most `N-1` deaths in the next time `h(ε)`. For with such a probability the particle that is farthest out stays alive and within `ε/4` of its place, and every other particle that dies in this time picks it at its first death and then also stays alive and within `ε/4` of the place where it was reborn. All these particles are at a distance of at least `ε/2` from 0, where the rate is at most `K(ε/2)`.

Suppose that `τ_∞ < ∞` and that `R ≥ ε` at times arbitrarily close to `τ_∞`. Let `t_1` be the first time with `R ≥ ε`, and let `t_{k+1}` be the first time with `R ≥ ε` after `N` more deaths have happened since `t_k`. All `t_k` are then before `τ_∞`. But each gap `t_{k+1} - t_k` is at least `h(ε)` with probability at least `p(ε)`, whatever the past. By the conditional form of the Borel-Cantelli lemma infinitely many gaps are at least `h(ε)`, so the `t_k` tend to infinity, a contradiction. So almost surely, if `τ_∞ < ∞`, then `R → 0`. Take `ε = 1, 1/2, 1/3, ...`.

By step 1 this has probability 0. So `τ_∞ = ∞` almost surely. ∎
