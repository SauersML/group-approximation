---
rg: 2
id: fleming-viot-three-particles-one-concave-function-proof
kind: route
target: fleming-viot-three-particles-one-concave-function
requires: [fleming-viot-breakdown-only-at-one-corner]
title: "Proof: the mean of log r with the weights of the race does not fall from one death to the next, because a particle that goes farther out gets a slower clock"
---

This is the proof of the theorem on the page `fleming-viot-three-particles-one-concave-function`. AI agents wrote it, and no human expert has read it.

## The setting

`0 < α ≤ 2π`. The wedge is the set of points with polar coordinates `r > 0`, `0 < θ < α`. Three particles move in it as independent Brownian motions. One that hits a side dies and is reborn at once at the place of one of the two survivors, each with chance 1/2. Write `b = log r`.

**Two facts about one particle.**

**(P1)** The radius solves `dr = dB + dt/(2r)` with a Brownian motion `B`, and `θ_t = θ_0 + β(A_t)`, `A_t = ∫_0^t ds/r_s²`, with a Brownian motion `β` that is independent of `r` (skew product). We let `r` and `θ` run on after the particle has left the wedge. It is alive at time `t` if `θ` has stayed in `(0,α)` up to `t`.

**(P2)** In the clock `A` the pair `(b, θ)` is a plane Brownian motion `(b_0 + γ, θ_0 + β)`, and the particle dies when `θ_0 + β` leaves `(0,α)`, at the clock time `σ`. This is independent of `γ`, and `E σ = θ_0(α - θ_0) ≤ α²/4`. So up to its own death `b` rises above `b_0` by at most `G = sup_(s≤σ) γ_s`, and `E G = E|γ_σ| ≤ (E σ)^(1/2) ≤ α/2`. In the same way `E sup_(s≤σ) |γ_s| ≤ α`. In particular `σ` is finite almost surely. The real time up to the death is `∫_0^σ e^(2(b_0 + γ_s)) ds`, which is then finite too. So almost surely every particle hits a side after a finite time, and there are infinitely many deaths.

## 1. The function V

**The race with reset.** Take two survivors at the angles `x` and `y`, both at radius 1, just before a rebirth. One of them, chosen with chance 1/2, is doubled. The three move in the wedge until one of them dies. Then both survivors are put back to radius 1 and keep their angles. Repeat. At each death one looks at which of the two particles of the start the survivors descend from. The race ends when both descend from the same one, the winner. `V(x,y)` is the probability that the particle at `x` wins.

**The race ends almost surely.** Let `T_x`, `T_y` be independent lifetimes for the starts `x`, `y` at radius 1. If `P(T_x < T_y) ≥ 1/2`, then with chance 1/2 the one at `y` is doubled, and then the one at `x` dies before both copies with chance `E[P(T_y > t)² at t = T_x] ≥ P(T_y > T_x)² ≥ 1/4`. The other case is the same. So every round ends the race with chance at least 1/8. Hence `V(x,y) + V(y,x) = 1`.

**Its equation.** For three particles at radius 1 and angles `x_1, x_2, x_3` let `T` be the first death among 1 and 2, and

`h(x_1,x_2;x_3) = E[ V(θ_3(T), angle at T of the survivor of 1 and 2) ; 3 is alive at T ]`.

This is the chance that the third wins. The first round gives

(1) `V(z,y) = ½ h(y,y;z) + ½ (1 - h(z,z;y))`.

**Hypothesis (C).** For every `y` in `(0,α)` the function `x → V(x,y)` is concave on `(0,α)`.

**Theorem.** If (C) holds for `α`, then almost surely the three particles do not all tend to the tip of the wedge, neither at a finite time nor as time goes to infinity. The same holds for a corner of opening `α` in a polygon.

(C) is used at one place only, in the Lemma of section 2: "`g` does not increase". It is not proved on this page.

## 2. The function F, and one line of descent

From now on the particles move without any reset. At a death with survivors at `(r,x)` and `(r',y)` put

`F = V(x,y) log r + V(y,x) log r'`.

It lies between `log r` and `log r'`. A change of scale by a factor `e^c` adds `c` to `F`.

Start three particles with `b_1, b_2, b_3` and let `F⁺` be the value of `F` at their first death. For `i = 1,2,3` let `T_i` be the first death among the other two, and `v_i` the angle at `T_i` of the survivor of these two. If `i` is alive at `T_i`, then `T_i` is the first death of all. If not, `i` is the first to die. So

(2) `F⁺ = Σ_i b_i(T_i) V(θ_i(T_i), v_i) 1{i alive at T_i}`.

**Lemma.** Under (C), the mean of the term `i` in (2) is at least `b_i(0) · p_i`, where `p_i = E[V(θ_i(T_i), v_i); i alive at T_i]`.

*Proof.* `T_i` and `v_i` do not depend on particle `i`. Fix them, `T_i = t` and `v_i = v`, and leave out the index `i`. By (P1) the mean of the term is `E[b(t) g(A_t)]` with

`g(s) = E[ V(θ_0 + β_s, v) ; θ_0 + β stays in (0,α) up to s ]`.

*`g` does not increase.* `V(·,v)` is concave, bounded and at least 0. Extend it to `[0,α]` by its limits `c_0, c_α ≥ 0`. Along the path stopped at the ends its mean does not increase, as it is concave. `g(s)` is this mean minus the mean of the end value over the paths that have stopped before `s`, and what is subtracted does not decrease.

*`b(t)` and `g(A_t)` are positively correlated.* If one adds a nondecreasing function to `B`, then `r` does not get smaller at any time, because the drift `1/(2r)` falls with `r`: as long as the new solution were below the old one, its drift would be the larger one. So `b(t)` gets no smaller, `A_t` no larger, `g(A_t)` no smaller. Both are increasing functions of the increments of `B`, which are independent, so by Harris' inequality `E[b(t) g(A_t)] ≥ E b(t) · E g(A_t)`. (For finitely many increments this is the usual inequality. Given the increments over the dyadic intervals of length `2^(-n) t`, the mean of each of the two functions is again increasing in them. Let `n → ∞`. `b(t)` has a second moment and `0 ≤ g ≤ 1`.)

*`E b(t) ≥ b(0)`.* The mean of `log|X|` over the circle of radius `ρ` around `X_0` is `max(log|X_0|, log ρ)`.

As `g ≥ 0`, together `E[b(t) g(A_t)] ≥ b(0) E g(A_t)`. Now take the mean over `T_i` and `v_i`. The left side is integrable by (P2), because particle `i` is alive at `T_i` wherever the term is not 0. ∎

## 3. From one death to the next, F does not fall in the mean

Let the survivors at a death be `z` with `log r = b` and `y` with `log r = 0`. By scaling this is no restriction. Then `F = b V(z,y)`.

**The one at `y` is doubled.** The copies have `b_1 = b_2 = 0`. The Lemma gives `E F⁺ ≥ b · p_3(b)`, where `p_3(b)` is the number `p_3` for a third particle that starts at radius `e^b`. Here `T_3` and `v_3` do not depend on `b`. Write `r_3(s) = e^b r̂(e^(-2b) s)`, where `r̂` starts at 1. Then

`A_(T_3) = ∫_0^(T_3 e^(-2b)) du / r̂(u)²`,

which does not increase with `b`. As `g` does not increase, `p_3(b)` does not decrease with `b`. And `p_3(0) = h(y,y;z)`. So for `b ≥ 0` and for `b ≤ 0`

`E F⁺ ≥ b · h(y,y;z)`.

**The one at `z` is doubled.** Shift all `b` by `-b`. Now the copies have 0 and the one at `y` has `-b`, and the case above gives `E F⁺ - b ≥ -b · h(z,z;y)`.

**Mean of both cases,** with (1):

`E F⁺ ≥ b [ ½ h(y,y;z) + ½ (1 - h(z,z;y)) ] = b V(z,y) = F`.

## 4. End of the proof

Let `F_n` be the value of `F` at the `n`-th death. Take `0 < R ≤ 1` and three starting points in the disc of radius `R` around the tip. Let `ν` be the first `n` such that a particle has left the disc before the `n`-th death. By section 3, `F_(n∧ν)`, `n ≥ 1`, is a submartingale. It is integrable by (P2).

*Its positive part has a bounded mean.* For `n < ν` we have `F_n ≤ log R ≤ 0`. Let `ν` be finite, and let `ζ` be the time when a particle leaves the disc. At `ζ` all three have `b ≤ log R ≤ 0`. By (P2), applied from `ζ` on, a survivor of the next death has at this death `b ≤ G_1 + G_2 + G_3` with `E G_i ≤ α/2`. So `E (F_ν)⁺ ≤ 3α/2`.

So `F_(n∧ν)` converges almost surely to a finite limit (Doob). If the particles all tend to the tip without leaving the disc, then `ν = ∞` and `F_n ≤ max b → -∞`. So this has probability 0.

If all three tend to the tip, then from some rational time on they do so without leaving the disc. There are countably many rational times, and the argument holds from every start. So the probability is 0.

**In a polygon** take `R` so small that the polygon and the wedge agree in the disc around the corner. As long as no particle leaves the disc, the process in the polygon is the process in the wedge. ∎

That a breakdown in a polygon without slits would have to happen at one corner is Theorem B of `fleming-viot-breakdown-only-at-one-corner`. With it, (C) for the opening of each corner excludes a breakdown of three particles in the polygon.

## 5. What is used of the plane

Five things. `log r` of a plane Brownian motion does not fall in the mean. The angle runs with the clock `∫ ds/r²` and is otherwise independent of `r`. The radius is a nondecreasing function of the noise that drives it. Up to the death, the largest value of `log r` has a finite mean. And all is invariant under a change of scale.
