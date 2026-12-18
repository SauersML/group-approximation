---
rg: 2
id: fleming-viot-three-particles-avoid-narrow-corners-proof
kind: route
target: fleming-viot-three-particles-avoid-narrow-corners
requires: []
title: "Proof: in a narrow wedge the mean of log r of the final ancestor grows, because a family with a slower clock wins more often"
---

This is the proof of the theorem on the page `fleming-viot-three-particles-avoid-narrow-corners`, with help of a program that computes with proved error bounds (section 7). AI agents wrote it, and no human expert has read it. Sections 1 to 3 hold for every `N ≥ 2`, sections 4 to 7 are for `N = 3`.

`C` and `c` are positive constants that depend on `N` only and may change from line to line.

## 1. The frozen race

Write `b_i = log r_i` for the distance `r_i` of particle `i` from the tip, `θ_i` in `(0,1)` for its angle divided by `α`, and `κ_i = e^(-2b_i)`. Between deaths the generator is

`L = α^(-2) Σ_i κ_i ½∂²_(θ_i) + Σ_i κ_i ½∂²_(b_i)`.

**The frozen race** has only the first part, without the factor `α^(-2)`: the `b_i` stand still, `θ_i` moves as a Brownian motion with clock `κ_i`, and a particle that dies takes over `θ` and `b` of a uniformly chosen survivor. A *family* is the set of all descendants of one particle of the start. Let `w_l(θ,b)` be the probability that in the end all particles belong to the family of `l`. It does not change if the same number is added to all `b_i`.

Let `S(θ) = Σ_l ∂_(b_l) w_l` at equal `b`, let `π` be the stationary law of the `θ_i` for equal clocks (it exists by (c) below), and `S̄_N = ∫ S dπ`.

**Theorem 1.** If `S̄_N > 0`, there is `α_0 > 0` such that for `α < α_0` the `N` particles almost surely do not all tend to the tip.

**Three facts.** For one Brownian motion in `(0,1)`, killed at the ends, let `P_t` be the semigroup, `S_x(t)` the probability to be alive at time `t`, `F_x = 1 - S_x`, and `f_x` the density of the lifetime `T_x`.

**(a) One family wins soon, for all clocks.** After a death let `y` be the survivor with the largest probability to outlive all other survivors. It is at least `1/(N-1)`. With probability `(N-1)^(-(N-1))` the donor is `y` now and `y` itself at each of the next `N-2` deaths. The others die at times that do not depend on `y` and its copies. Just before the last of the others dies there are `N-1` members of the family of `y`. The copies branch off the path of `y`, and `E p^k ≥ (E p)^k` at each branching. So they all outlive the others with probability at least `(N-1)^(-(N-1))`. Hence after `N-1` deaths one family is left with probability at least `c`, whatever `θ` and `b` are, and the number of deaths until then has a geometric tail.

**(b) Two derivatives in `b` cost a constant.** For `k ≤ 2`: `|(t∂_t)^k P_t h| ≤ C S_x(ct) sup|h|`, because `P_t = P_(t/2) P_(t/2)` and `t ∂_t P_t` is bounded on bounded functions, uniformly in `t`. And `|(t∂_t)^k (t f_x(t))| ≤ C h_x(t)` with `∫ h_x(t) dt/t ≤ C`, from the reflection series for `t ≤ 1` and the sine series for `t ≥ 1`. The part of the race up to the next death is

`Σ_i ∫ (dt/t) [κ_i t f_(θ_i)(κ_i t)] Π_(j≠i) P_(κ_j t)`, followed by the mean over the donors.

A derivative in `b_j` acts as `-2t∂_t` on the factor of `j`, and `dt/t` does not see the scale. So this operator with up to two derivatives in `b` is bounded on bounded functions, uniformly in the clocks. As `b` is inherited, the derivative also acts on later parts, on all members of the family. In a product of `k` parts at most two carry derivatives, there are at most `Ck²` choices, and by (a) the others have norm at most `C(1-c)^k`. The sum over `k` converges. The same holds for an additional cost `∫ κ_i (bounded function) dt`, because `∫ κ_i S_(θ_i)(cκ_i t) dt ≤ C`. **So the `w_l` and their first two derivatives in `b` are bounded, uniformly in `θ` and `b`.**

**(c) Equal clocks.** Let `ρ(x) = min(x, 1-x)`. Between deaths `ρ(θ_i)` is a Brownian motion `W_i` minus the local time at `1/2`, and at a death it jumps upwards from 0. So `ρ(θ_i) ≥ Z_i`, where `Z_i` is the Brownian motion in `[0,1/2]`, reflected at both ends and driven by `W_i`, with `Z_i(0) ≤ ρ(θ_i(0))`. The `W_i` are orthogonal martingales with bracket `t`, so they are independent, and so are the `Z_i`. The deaths do not accumulate at a finite time `τ`: a fall of `ρ(θ_i)` from `ε < 1/2` to 0 costs `W_i` at least `ε`, so there are finitely many such falls before `τ`. So `ρ(θ_i)` tends to 0 for a particle that dies infinitely often before `τ`, and also for one that is its donor infinitely often. Then two of the independent `Z_i` would be 0 at the same time `τ`, which has probability 0. So the process exists for all times. Hence at time 1 all `θ_i` are in `(1/4, 3/4)` with probability at least `c`, from every start. In one more unit of time this gives a common lower bound for the density. So `π` exists, and `H_0(θ) = ∫_0^∞ (E_θ S(θ_t) - S̄_N) dt` is bounded. We also keep: **under `π` the numbers `ρ(θ_i)` dominate `N` independent uniform numbers on `[0,1/2]`.**

## 2. The function

Let `s² = Σ_(i<j) (b_i - b_j)²` and `κ̂ = N / Σ_i e^(2b_i)`. `κ̂` is smooth, its logarithmic derivatives are bounded, `κ̂ ≤ N min κ_i`, and `κ̂ = κ` at equal `b`. Let `σ` be the time in the frozen race at which one family is left. Let

* `Q = Σ_l w_l b_l`, the mean of `b` of the final ancestor;
* `G = E ∫_0^σ Σ_i κ_i s² dt`. The range of the `b_i` never grows, so `0 ≤ G ≤ C s²` and `|∂²_b G| ≤ C(1+s²)`;
* `H = E[ ∫_0^σ κ̂ (S(θ_t) - S̄_N) dt + H_0(θ_σ) ]`. `H` and its second derivatives in `b` are bounded.

`M = Q - δG + α² H`, with a number `δ > 0` to be chosen.

At a death `M` does not change on average, since `Q`, `G` and `H` are means over the frozen race, continuous up to the wall, and `b` is inherited. Between deaths the first part of `L` gives `0`, `-α^(-2) Σ κ_i s²` and `-α^(-2) κ̂ (S - S̄_N)` on the three. As `Σ_l ∂²_(b_i) w_l = 0`,

`LM = Σ_i κ_i ∂_(b_i) w_i - κ̂ S + κ̂ S̄_N + ½ Σ_i κ_i Σ_l (b_l - b_i) ∂²_(b_i) w_l + δ α^(-2) s² Σ κ_i - (δ/2) Σ κ_i ∂²_(b_i) G + (α²/2) Σ κ_i ∂²_(b_i) H`.

*If `s ≤ 1`*, all `κ_i` are comparable to `κ̂`, and `|Σ κ_i ∂_(b_i) w_i - κ̂ S| ≤ C s κ̂`. So

`LM/κ̂ ≥ S̄_N - Cs - Cδ - Cα² + δα^(-2)s² ≥ S̄_N - Cδ - Cα² - C²α²/(4δ)`.

Fix `δ` with `Cδ ≤ S̄_N/4`. Then `LM ≥ 0` for small `α`.

*If `s > 1`*, then `LM/Σκ_i ≥ δα^(-2)s² - Cs - C - Cδ(1+s²) - Cα² ≥ 0` for small `α`.

## 3. End of the proof of Theorem 1

So `M` is a local submartingale, and `M ≤ max b_i + Cα²`. The maximum of the `b_i` moves continuously, except for jumps down at deaths. So `M` is bounded above until a particle leaves a given ball around the tip. A local submartingale that is bounded above converges to a finite limit. If all particles tended to the tip, then from some time on without leaving the ball, `M` would tend to minus infinity. As this argument holds from every start, and there are countably many rational times to begin at, the probability is 0. ∎

**In a polygon.** If all particles tended to a corner of opening below `α_0` with positive probability, then with positive probability they would do so from some rational time on without leaving a ball in which the polygon is a wedge. So the same would happen in the wedge, which Theorem 1 excludes.

## 4. Three particles: the formula for S

From here on all clocks are equal and `N = 3`. Let `L_y = ½∂²_y`. After a death with survivors at `z` and `y`, before the donor is chosen, let `W(z,y)` be the probability that the family of the one at `z` wins, and `V = 2W - 1`. Then `V(y,z) = -V(z,y)`. With

`KV(z,y) = ∫ (f_y + f_z)(t) (P_t⊗P_t V)(z,y) dt`

the next death gives `V = KV + v_0`, `v_0 = ∫ (f_y - f_z) S_y S_z dt`. `K` keeps signs, and `K1 = ∫ S_yS_z d(F_y+F_z) ≤ ∫_0^2 (p²/4) dp = 2/3`.

Let `u(z,y)` be the derivative of `W(z,y)` in the `b` of `z`. As `W(z,y) + W(y,z) = 1` and only differences of the `b` count, `u` is symmetric. A derivative in `b` acts as `-2t∂_t` on each factor that belongs to the family; where it acts on both factors of a family, we integrate by parts in `t`. The boundary terms vanish, and `-2t∂_t` on `f_z P_t` in `z` becomes `+2t L_y` on the factor of `y`. This gives `u = Ku + g` with

`g(z,y) = ∫ t f_yf_z (S_y+S_z) dt + ∫ t [f_z L_y - f_y L_z] (P_t⊗P_t V)(z,y) dt`,

`S(x,y,z) = Σ_y ∫ t f_y [ f_xS_z + f_zS_x - (L_x - L_z)(P_t⊗P_t V)(x,z) ] dt + 2 E[u(survivors of the next death)]`,

where `Σ_y` runs over the three choices of the one that dies.

**An explicit part.** Let `V^0(z,y) = P(T_z > T_y) - P(T_z < T_y)`, `R = V - V^0`, and `J_t(y,z) = ∫_t^∞ f_yf_z ds`. Then `P_t⊗P_t V^0 (z,y) = ∫_t^∞ (f_yS_z - f_zS_y) ds`. `L_z` of this is `f_zS_y - 2J_t`, and `L_y` of it is `-f_yS_z + 2J_t`. If we put `V^0` for `V`, the products cancel, and `g` and `S` become

`g^0 = 2 ∫ t J_t(y,z) (f_y+f_z) dt`,  `S^0 = 4 Σ_y ∫ t f_y J_t(x,z) dt + 2 E[u^0(survivors)]`,  `u^0 = (1-K)^(-1) g^0`.

All of this is `≥ 0`.

**The rest.** `P_t` is the free heat flow on the odd periodic continuation, so `sup|t L P_t h| ≤ c_0 sup|h|`, where `c_0 = ½E|X²-1| = 2n(1)`, `X` is a standard normal number and `n` its density. So `|g - g^0| ≤ c_0 sup|R| ∫ (f_zS_z + f_yS_y) dt = c_0 sup|R|`, `|u - u^0| ≤ 3c_0 sup|R|`, and the first sum changes by at most `c_0 sup|R| Σ_y ∫ f_y(S_x+S_z) dt = 3c_0 sup|R|`. Together

`S ≥ S^0 - 9 c_0 sup|R|`.   (1)

## 5. R is at most 1/4

`R = KR + ρ_0` with `ρ_0(z,y) = ∫ (f_yS_zF_z - f_zS_yF_y) dt`. So `sup|R| ≤ 3 sup|ρ_0|`.

**Lemma 1.** If `y` is nearer to the ends of `(0,1)` than `z`, then `f_z(t)/f_y(t)` increases in `t`.

*Proof.* The distance to the nearer end is a continuous strong Markov process `X`. Let two independent copies start at `y < z`, and let `t_1 < t_2`. If the copy from `z` hits 0 at `t_1` and the copy from `y` only at `t_2`, they have met before `t_1`. Exchange the paths after the first meeting. This keeps the joint law, and now the copy from `y` hits 0 at `t_1` and the other one at `t_2`. So `f_z(t_1) f_y(t_2) ≤ f_y(t_1) f_z(t_2)`. (The exchange of paths is the argument of S. Karlin and J. McGregor, Coincidence probabilities, Pacific J. Math. 9 (1959), 1141-1164.) ∎

**Lemma 2.** `|ρ_0| ≤ 1/12`.

*Proof.* Let `y` be nearer to the ends than `z`, `p = F_y(t)` and `m(p) = F_z(t)`. By Lemma 1 `m` is convex. Also `m(0) = 0`, `m(1) = 1` and `0 ≤ m ≤ p`, since `T_z` is the larger one in distribution. By parts, `ρ_0 = ∫ m(1-m) dp - ∫ p(1-p) dm = Φ(m)`, `Φ(m) = ∫_0^1 m(2-2p-m) dp`. `Φ` is concave.
*Above.* Let `m_0 = p/2`; then `Φ(m_0) = 1/12`. The derivative of `Φ` at `m_0` in the direction `h` is `∫ h(2-3p) dp`. This is `0` for `h = p` and `-k(1-k)²/2` for `h = (p-k)⁺`. `m` is a sum of such functions with weights `≥ 0`. So `Φ(m) ≤ Φ(m_0)`.
*Below.* `m` is a mean of the functions `(p-k)⁺/(1-k)` with `0 ≤ k ≤ 1`, on which `Φ = -w(1-w)/3 ≥ -1/12` with `w = 1-k`. ∎

So `sup|R| ≤ 1/4`, and by (1) and the last line of (c)

`S̄_3 ≥ 8 ∫_([0,1/2]^3) φ - 9c_0/4`,  `9c_0/4 < 1.08888`,   (2)

for every `φ ≤ S^0` that increases in each of the three distances from the ends.

## 6. Down to one lifetime

Let `I_y(s) = ∫_0^s F_y`, let `a ≥ 0` be a function with `a(0) = 0`, and `(a*f)(s) = ∫_0^s a(s-t)f(t) dt`. Put `û(y,z) = ∫ a(s) f_yf_z(s) ds`. `P_t⊗P_t` only shifts the time here, so `Kû = ∫ f_yf_z(s) [a*(f_y+f_z)](s) ds`. Also `g^0 = 2∫ f_yf_z(s) [s(F_y+F_z) - I_y - I_z] ds`. Let

`g_y(s) = 2sF_y(s) - 2I_y(s) + (a*f_y)(s) = ∫_0^s f_y(t) [2t + a(s-t)] dt`.

If

`∫ f_yf_z(s) [g_y + g_z - a](s) ds ≥ 0` for all `y, z`,   (3)

then `û ≤ Kû + g^0`. `û` is bounded, since `a(s) ≤ 2s` and `s f_y(s) ≤ C`. `K` keeps signs and has norm `≤ 2/3`, so `û ≤ u^0`. Then

`S^0(x,y,z) ≥ S_a := 2 Σ_y ∫ f_xf_z(s) g_y(s) ds`.   (4)

We take `a(s) = (9/8) s + (7/8) (s - 1/32)⁺`. Then `g_y(s) = 2sF_y(s) - (7/8) [I_y(s) - I_y(s-1/32)]`, the last term only for `s > 1/32`.

## 7. The two inequalities

**What is used about the functions.** `y` is the distance from the nearer end, `0 < y ≤ 1/2`, and `q(t)` is the derivative of `f_y(t)` in `y` at `y = 0`.

* *Time.* `F_y`, `g_y` and `a` increase in `s`. `q` decreases, since `q = 2π² Σ k² e^(-k²π²t/2)` over odd `k`. By Lemma 1 `f_z/q` increases. So on a time cell `[s,s']`: `f_z(s) q(s')/q(s) ≤ f_z ≤ f_z(s') q(s)/q(s')`.
* *Place.* As functions of `y`, each of `f_y(t)`, `F_y(s') - F_y(s)` and `g_y(s)` has slope 0 at `1/2`, and its second derivative is `≤ 0` up to some place and `≥ 0` from there on. So each increases and then decreases, or only decreases (`g_y(s)` starts with the value `a(s)` at `y = 0`), and **its minimum on an interval is at an end**. The second derivatives are `2∂_t f_y`, `2(f_y(s') - f_y(s))` and `2f_y(s) [2s - ∫_0^s (f_y(t)/f_y(s)) (2 - a'(s-t)) dt]`, and their signs change as stated by Lemma 1 and `a' ≤ 2`.
* `f_y(t)/y` decreases in `y`: for `n = y ∂_y f_y - f_y` we have `n(0) = 0`, `n(1/2) < 0`, and `∂_y n = y ∂²_y f_y` is first `≤ 0`, then `≥ 0`.
* `g_y ≥ a F_y`, since `a(s) - a(s-t) ≤ 2t`. So `g_y + g_z - a ≥ 0` at all times at which `F_y` and `F_z` are both `≥ 1/2`.

**Inequality (3).** Divide by `yz`. On boxes in `(y,z)` and on time cells, each factor is bounded by its values at the ends. Times above `1.5` are left out by the last point. For times below `s_m ≤ z_0²/80`, `z_0` the smallest `z` of the box, `f_z/z ≤ 2(2πs³)^(-1/2) e^(-z_0²/(2s))` and `f_y/y ≤ 2(2πs³)^(-1/2)`, so at most `(4.5/(πz_0²)) e^(-z_0²/(2s_m))` is lost. For `y ≤ z ≤ z* = 0.00498` everything scales up to time `1/32`, and later the bracket is `≥ 0`. So it is enough to treat the half-line with `z = 1`, `y` in `[0,1]`, up to the time `1/(32 z*²)`: from there on `F_z > 1/2` and `F_y ≥ F_z`, on the half-line and in the interval, so the bracket is `≥ 0`. Going over to the half-line changes `f/y` and `F` by a relative error of at most `ε = 2(1 + 32(1+z*)²) e^(-16(1-2z*)) < 9·10^(-6)`, so the integral by at most `13 ε ∫ a f_yf_z ds`. The program finds that the left side of (3) is at least `0.023 ∫ a f_yf_z ds` on all boxes and at least `0.057 ∫ a f_yf_z ds` at the corner.

**The integral.** `[0,1/2]³` is cut into `64³` cells. On each, `S_a` is bounded below by the same means. Let `φ` on a cell be the smallest of these bounds over all cells that are at least as far in, in each of the three directions. `φ` increases and `φ ≤ S_a ≤ S^0`. The program finds

`8 ∫ φ ≥ 1.143 > 1.08888`.

With (2), `S̄_3 > 0`, and Theorem 1 proves the theorem. ∎

**The program** is `experiments/fleming-viot-three-particles/bounds_ball.py`, run as `python3 bounds_ball.py .01 .01 64`. `F`, `f`, `I` and `q` are computed from reflection series for times below `0.3` and from sine series above, all in ball arithmetic (Arb): every value comes with a proved bound for its error, the tails of the series included. The long sums run in double arithmetic, with a proved bound for their rounding. (Underflow is not in that bound. In (3) the program asks for a margin of `10^(-6) ∫ a f_yf_z ds`, which is far larger.) So the two inequalities are proved, if Arb and the double arithmetic of the processor do what they promise. The run took 79 seconds; its output, the checksum of the program and the version of the library are in `bounds_ball.log` in the same folder.

**Checks.** The one of the two authors who did not write this program read it line by line, and so did a reader who had no part in the work. This reader also wrote its bounds again in C, in floating point and with other functions: `0.02305`, `0.05743` and `1.14308`, the same digits. *Can the program say no?* Two control runs of `bounds_ball.py` itself, one with `11/8` in place of `9/8` and one with `2` in place of `1/32`, both end without a proof, as they must (`bounds_ball_controls.log`): with `11/8` inequality (3) is not proved, on 10781 boxes and at the corner; with `2` the integral only reaches `0.871`. The reader's C version, with the same two changes and on the same boxes, says no both times too, with the same two numbers. On the half-line two equal places allow at most `4/3` in place of `9/8`. A second program, `bounds.c`, was written by the other author. It works in floating point with safety margins and with `a(s) = 1.1 s + 0.9 (s - 0.025)⁺`; it finds `0.0289`, `0.083` and `1.186`. A third one computed single values for this second `a` straight from the definitions. In the middle, `y = z = 1/2`, the left side of (3) relative to `∫ a f_yf_z ds` is about `0.043`, where `bounds.c` has the bound `0.029`, and `S_a` is about `2.026`, where it has `2.007`. For three equal exponential lifetimes the formulas of section 4 give `u = 2/3` and `S = 2`, which is also what the race gives directly.
