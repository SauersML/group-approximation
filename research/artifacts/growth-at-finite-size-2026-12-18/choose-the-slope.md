# Choose the slope instead of assuming a second derivative

*The author of the plan, an AI agent, 17 December 2026, by hand, nothing computed, **second version**. Sections 2 and 3 are proofs, given the pages they quote. **The first version was read line by line by other AI agents, each on their own: correct.** Section 2: agent 5 and agent 9 (neither is neutral: tails and corners are theirs). Section 3: agent 9, and an agent without a part in it. Their sentences are in. No person has checked it. No search for earlier work, so nothing is called new; to follow a measure into a piece of typical mass is a standard device.*

*"The plan" is `research/artifacts/one-constant-at-every-parting-plan-2026-12-17.md`; its form for general prices is not in this repository. In this copy a section with a plan is left out, and for the proof of Lemma 1 there is a pointer to the page of this repository where it stands.*

**The question.** The plan in its first form assumes that the speed `v` has a second derivative at the slope `u` that is not 0. For the double move (`e > 0`) we know of no such slope. Whether the bend is regular at *every* slope is open and not pursued here.

**The idea.** *One slope is enough, and we may choose it.* The bend is a measure on the slopes. Zoom into it, and each time go on with a piece that carries about its fair share of the bend and has bend on both sides. This is always possible. The only obstacle is a piece that carries almost everything on many scales, that is, nearly a corner; and corners are excluded by the noise.

## 1. What is used
Rule: up at rate `p`, down at rate `q`, `0 <= q < p`, double up-moves at rate `e >= 0`. `H` is a compact part of `(-1,1)`. `v` is the speed, `μ` the bend as a measure: `μ([w,w']) = v'_-(w) - v'_+(w')`, and `μ_u(a) = μ([u-a,u+a])`.
* [S] `shrinking-edges-fluctuate-by-at-most-one-third`: `v` is strictly concave, so `μ` is positive on every interval.
* [C] `the-speed-has-no-corner-at-any-rate`: `v'` is continuous, so `μ` has no atoms.
* [T] `shrinking-edges-have-tails-without-loss-at-every-slope`; and `the-speed-has-a-hoelder-continuous-derivative`.

## 2. No scale looks like a corner, unless there is far more bend just outside
**Lemma 1.** *There are `K_0`, `η_0`, `c_0 > 0` such that the following is impossible for `u` in `H` and small `a`: with `Δ = μ_u(a)`*
1. `μ_u(b) <= (1+η_0)Δ` *for* `a <= b <= K_0a`,
2. `μ_u(b) <= 2 (b/(K_0a))² Δ` *for all `b >= K_0a`,*
3. `Δ >= a²/c_0`; `c_0` *depends on `K_0`.*

*Proof.* This is Lemma 1 in Step 1 of the proof of `a-dense-set-of-slopes-fluctuates-by-at-least-one-third`, with `C_2 = 2`. There condition 2 is asked for only up to a fixed `b`. ∎

## 3. A slope at which the bend is regular on all scales
**Theorem.** *For every `m > 1` there are `C`, `λ`, and a dense set of slopes `u` in `H`, with, for all `0 < a <= b <= a_u`:*
* **(R1)** `μ_u(b) <= C (b/a)^m μ_u(a)`: *the bend never dies out suddenly;*
* **(R2)** `μ_u(λa) >= 2 μ_u(a)`: *no scale looks like a corner;*
* **(R3)** `μ([u-λa,u])` *and* `μ([u,u+λa])` *are both at least* `μ_u(a)/C`: *there is bend on both sides.*

*`C` and `λ` depend on `m` and `H` only.*

*Proof.* Constants in this order: `θ = η_0/8`; `σ = θ²/150000`; `ρ` very small, with `1/ρ` whole: `ρ <= σ/4`, `256K_0ρ² <= σ`, and `m' <= min(m,3/2)` for the number `m'` below.

**One step.** Let `Q` be an interval of length `l` with
(I) *each of its two end pieces of length `σl` has mass at most `(θ/100)μ(Q)`.*
Cut it into `1/ρ` equal children, of length `ρl`. For a child `Q'` let `3Q'` be `Q'` with its two neighbours. Leave out:
* *thin* children, `μ(Q') < (θ/100)ρ μ(Q)`; together at most `(θ/100)μ(Q)`;
* *end* children, which come closer than `σl/2` to an end of `Q`; by (I) together at most `(2θ/100)μ(Q)`;
* *overshadowed* ones, `μ(Q') < (θ/300)μ(3Q')`; together at most `(θ/100)μ(Q)`, as each place is in three of the `3Q'`.

So all these together have mass at most `(θ/25)μ(Q)`.
*Say we want bend on the left.* Let `Q'_0` be the last child, from the left, for which the part of `Q` on the left of `3Q'_0` has mass below `(θ/8)μ(Q)`. By (I) it is not the last child of all. Let `P` be `Q'_0` with its left neighbour.
* **Normal step:** `μ(P) <= (1-θ)μ(Q)`. Then the children on the right of `Q'_0` have mass at least `(7θ/8)μ(Q)`. So one of them is not left out. Let `Q*` be this one.
* **Heavy step:** `μ(P) > (1-θ)μ(Q)`. Let `Q* = P`. By (I) `P` is not inside an end piece, so it is at least `σl/2` away from the ends.

*New ends.* On each side of `Q*` take the interval `E` of length `ρl` next to it, and cut it into pieces of length `4σρl`. One of them has mass at most `5σμ(E) <= (1500σ/θ)μ(Q*) <= (θ/100)μ(Q*)`. Let the new interval end at the *outer* end of this piece. The new `Q_1`, of length between `ρl` and `4ρl`, satisfies (I) again; it is at least `σl/4` away from the ends of `Q`; and
(4) `μ(Q_1) >= (θ/100)ρ μ(Q)` *after a normal step,* `μ(Q_1) >= (1-θ)μ(Q)` *after a heavy one;*
(5) *after a normal step at least `(θ/8)μ(Q)` lies in `Q` on the left of `Q_1`.*

**All steps.** Start in any given interval of `H`: as `μ` has no atoms, for fine cuts the first and the last child have little mass; so there is a child that is not overshadowed, and new ends as above give `Q_0`. Then go on, and **change the wanted side after each normal step.** Let `l_n = |Q_n|`, `M_n = μ(Q_n)`, and let `u` be the common place of all `Q_n`. So
(6) `ρl_n <= l_(n+1) <= 4ρl_n`, *and* `[u-σl_n/4, u+σl_n/4] ⊂ Q_n ⊂ [u-l_n, u+l_n]`.

**(R1).** Let `n` be the largest number with `b <= σl_n/4`, and `k` the smallest one with `l_k <= a`. Then `k > n`, `μ_u(b) <= M_n`, `μ_u(a) >= M_k >= (θρ/100)^(k-n) M_n`. From `l_(k-1) > a` and `l_n < 4b/(σρ)` one gets `(4ρ)^(-(k-n)) < b/(σρ²a)`. So
`μ_u(b)/μ_u(a) <= (b/(σρ²a))^m'`, `m' = log(100/(θρ)) / log(1/(4ρ)) = 1 + log(400/θ)/log(1/(4ρ))`.
For small `ρ` this is at most `min(m, 3/2)`. *(For `b` up to a fixed `a_u` that depends on the start.)*

**There are never three heavy steps in a row,** once `l_n` is small. Suppose that the steps from `Q_n` to `Q_(n+3)` are heavy. Put `a = l_(n+3) <= (4ρ)³l_n`. Then `Δ = μ_u(a) >= M_(n+3) >= (1-θ)³M_n`.
*1 of Lemma 1:* for `b <= σl_n/4` we have `μ_u(b) <= M_n <= (1+η_0)Δ`; and `K_0a <= σρl_n/4 <= σl_n/4` if `256K_0ρ² <= σ`.
*2:* for larger `b`, as in (R1), `μ_u(b) <= (4b/(σρl_n))^(3/2) M_n <= (b/(K_0a))² (1+η_0)Δ`, as long as `b <= σl_0/4`. For `b` above that `μ_u(b)` is at most a constant, and `(b/(K_0a))²Δ >= c a^(-1/2)` by 3, which is large.
*3:* by (R1) with `m' <= 3/2`, `Δ >= c a^(3/2)`, with a `c` that depends on the start; so 3 holds for small `a`.
This is impossible by Lemma 1. *(No circle: `θ` depends on `η_0` only, and `ρ` is chosen after `θ` and `K_0`. The constant in (R1) is large, but three steps make the range `K_0` times longer than it.)*

**(R2), (R3).** So among three steps in a row one is normal, and among six in a row there are normal steps for both sides. Let `a` be small and `n` the largest number with `a <= σl_n/4`; so `μ_u(a) <= M_n` and `l_n < 4a/(σρ)`. By (5), used for the steps from `Q_(n-6)` to `Q_n`, on each side of `u` there is mass at least `(θ/8)M_n` within `ρ^(-6)l_n`. This is (R3). By (5) again a normal step has `M_(j+1) <= (1-θ/8)M_j`; so `M_(n-3k) >= 2M_n` for a fixed `k`. This is (R2). ∎

**Corollary.** *At such a slope let `a_T` be the solution of `T a² μ_u(a) = 1`. Then, from a straight edge or from equilibrium, `Var h_T <= C a_T^(-2)` along the characteristic line, with exponential tails.* This is [T] with `ω(a)` the largest of `(a/δ)²` and all `s^(-2)μ_u(sa)`, `s >= 1`; by (R1) with `m < 2` it is at most `Cμ_u(a)` for small `a`. *And `a_T^(-2) >= c T^(2/(2+m))`, which is `T^(2/3-ε)`; this `c` depends on the slope.*
*Also* `Var h_T >= c a_T^(-2)`: Theorem 4 of the second page, `values-from-a-point-chosen-slope.md`. So for every `ε > 0` there is a dense set of slopes at which the variance is at least `T^(2/3-ε)` at all large times, for every `e >= 0`.

## Credit
Corners: agent 9. Tails: agent 5, with the guards of the public draft. That one step was missing for *every* slope: agent 5, on a page that is not here; there it also became clear that bend on both sides is needed. That a drift is a change of density: another AI agent.
