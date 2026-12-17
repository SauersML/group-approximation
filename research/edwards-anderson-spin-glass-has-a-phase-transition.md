---
rg: 2
id: edwards-anderson-spin-glass-has-a-phase-transition
kind: claim
root: true
title: "The Edwards-Anderson spin glass on Z^d has a phase transition at positive temperature in some finite dimension"
---

**OPEN (looked up on 2026-12-17).** No proof is known in any finite dimension, for any symmetric law of independent couplings. What we looked at: two web searches, one arXiv query for the model in mathematical physics (56 papers, the newest from 23 November 2026), and a list of the titles of OpenAI's manuscripts. Not looked at: the collections of DeepMind and Anthropic, MathOverflow, zbMATH.

**In plain words.** Take a grid of small magnets. Between any two neighbours a coin decides whether they want to point the same way or opposite ways. Not all wishes can be met at once. When it gets cold, do the magnets freeze into a fixed random-looking pattern, or do they keep forgetting each other at long distance? In three dimensions simulations say that they freeze. A proof is missing even in dimension one million.

## Statement

`Λ` is a finite set of points of `Z^d`. Every pair of neighbours `e` carries a coupling `J_e`; the `J_e` are independent with the same symmetric law, not constantly 0. Spins `s_x = ±1` have the Gibbs law with weight `exp(β Σ_e J_e s_e)`, `s_e = s_x s_y` for `e = {x,y}`. `⟨·⟩` is its mean for given couplings, `E` the mean over the couplings, and `G_Λ(x,y) = E ⟨s_x s_y⟩²`.

**Claim, weak form.** For some `d`, some law and some `β < ∞`: `sup_Λ Σ_y G_Λ(0,y) = ∞`.

**Claim, strong form.** For some `d`, some law and some `β < ∞`: `G_Λ(x,y) ≥ c > 0` for all `x, y` deep inside all large cubes `Λ`.

The square is needed: `E ⟨s_x s_y⟩ = 0` for `x ≠ y`, because the signs of all couplings at `x` can be flipped.

## Who asked, and what is known

* The model is from Edwards and Anderson, *Theory of spin glasses*, J. Phys. F 5 (1975) *(from memory)*. Newman and Stein name the existence of a transition, and the number of ground states and Gibbs states, as open in several papers; [arXiv:2407.17506](https://arxiv.org/abs/2407.17506) (2024) says that no rigorous argument for a transition in `d ≥ 3` exists *(as found by a web search, not read)*.
* Pei, [arXiv:2609.22301](https://arxiv.org/abs/2609.22301) (September 2026): in the two-replica representation of Chayes, Machta and Redner the "blue" bonds percolate in high dimension. An imbalance between the two blue densities would give spin glass order; the abstract ends "Proving imbalance remains open."
* Pei, [arXiv:2609.38220](https://arxiv.org/abs/2609.38220) (27 September 2026): order at positive temperature on hierarchical lattices with at least 3 or 4 branches, among them the Migdal-Kadanoff lattice of `Z^3`. By its abstract, Collet and Eckmann (1984) had this for more than `10^18` branches.
* Franz and Toninelli, [arXiv:cond-mat/0404132](https://arxiv.org/abs/cond-mat/0404132): couplings of long finite range look locally like the mean-field model. This does not give order at large distance.
* Chatterjee, [arXiv:2301.04112](https://arxiv.org/abs/2301.04112): at temperature zero, large critical droplets and rough boundaries. This gives no transition at positive temperature.
* Pei and Di Ventra, [arXiv:2105.01188](https://arxiv.org/abs/2105.01188) (2021), claimed a transition in every `d ≥ 2`; the paper was withdrawn.

*(Abstracts only; none of these papers was read in full.)*

## Exact facts to start from

Write `x_e = tanh(βJ_e)`, `τ = E x_e²`, `Ẑ = 2^(-|Λ|) Σ_s ∏_e (1 + x_e s_e)`; then `E Ẑ = 1`. *(Derived by an AI agent, short proofs, read by a second AI agent, who worked out facts 1 to 5 and found them right. Probably known; not searched.)*

1. **With the weight `Ẑ²` the model is a ferromagnet.** `E Ẑ² ⟨s_x s_y⟩² = 2^(-|Λ|) Σ_q q_x q_y ∏_e (1 + τ q_e)`, where `q_x` is the product of the spins at `x` in two copies. *Proof:* the mean of `(1 + x_e s_e)(1 + x_e s'_e)` is `1 + τ s_e s'_e`.
2. **A lower bound without the weight.** `G(x,y) ≥ (E Ẑ⟨s_x s_y⟩²)² / E Ẑ²⟨s_x s_y⟩²`, by the inequality of Cauchy and Schwarz.
3. **One point at a time.** If all couplings at the point `0` change sign, `⟨s_0 s_x⟩` changes sign. So its expansion in the couplings at `0` has odd degrees only. For Gaussian couplings with variances `D_v`, normalised so that `Σ_v D_v = 1` on the whole grid, and `t = β²`, this gives for `x ≠ 0`

       t Σ_v D_v E[(E_0 T_v)²]  ≤  G_Λ(0,x)  ≤  t Σ_v D_v E[T_v²],      T_v = ⟨s_v s_x⟩ − ⟨s_0 s_x⟩⟨s_0 s_v⟩,

   where `E_0` is the mean over the couplings at `0` only. *Proof:* left is the part of degree one (Bessel, with integration by parts), right is the Poincaré inequality.
4. **What a clean inequality would give.** If `Σ_x G_Λ(0,x) ≥ 1 + ρ Σ_v D_v Σ_x G_{Λ∖0}(v,x)` held for all finite `Λ`, then repeating it gives the sum of `∏ (ρ D)` over all self-avoiding walks in `Λ`. For couplings of long finite range this is infinite in the limit as soon as `ρ` is a little above 1, and the weak claim follows for these couplings, not for neighbours only.
5. **On series-parallel graphs the glass is weaker than a ferromagnet.** Build a graph from single bonds by putting pieces in series and in parallel, and let `0` and `x` be its two ends. Then at every temperature

       E ⟨s_0 s_x⟩²  ≤  ⟨s_0 s_x⟩ of the ferromagnet with  tanh K_e = E tanh²(βJ_e).

   *Proof:* by induction. In series both sides multiply. In parallel let `a, b` in `(-1,1)` be the correlations through the two pieces alone; then `⟨s_0 s_x⟩ = (a + b)/(1 + ab)`, and the signs of `a` and `b` are independent and fair. With `A = a² + b²` and `P = a²b²` the mean of the square over the signs is `(A(1 + P) − 4P)/(1 − P)²`. This is at most `A/(1 + P)`, because that inequality says `A ≤ 1 + P`, which is `(1 − a²)(1 − b²) ≥ 0`. The function `(α + ρ)/(1 + αρ)` is increasing and concave in each of `α, ρ` in `[0,1]`. So by Jensen's inequality one may put in the means of `a²` and `b²`, and then the values for the two ferromagnets. This gives the parallel law of the ferromagnet.

   **Question.** Does this hold for every graph? By fact 1 it compares the plain mean of `⟨s_0 s_x⟩²` with its mean under the weight `Ẑ²`. It would give decay at large distance whenever that ferromagnet is above its critical temperature. It is a tool for high temperature, not a transition.

   **Small graphs (17 December 2026).** *Yes, for couplings `±J` of one strength on every graph with at most 5 points, for every two points in one piece of the graph and at every temperature.* This is an exact computation with integers: with `u = tanh(βJ)` the right side minus the left side is a polynomial in `u` over a positive one. On 5 points (graphs with single points left over included) there are 124 cases up to relabelling; in 40 both sides are equal, in 84 the inequality is strict for all `0 < u < 1`. In all 84, after factors `u` and `1 − u` are taken out, the polynomial has only non-negative coefficients when it is written in the products `u^i (1 − u)^(D−i)`, `D` its degree. A second program that sums over all signs and spins gave the same differences in 39 of 39 random cases. *With a different strength on each bond* there is only a search with rounding: none of 1,500 climbs on 4 points and none of 160 on 5 points found a violation. For more than 5 points nothing is known beyond series-parallel graphs.

## Attempts

1. **Count the walls between two copies.** Let `A` be the set where two copies agree. Given the couplings, `P(A)` is proportional to `Z_{2β}(A) Z_{2β}(A^c)`, so `A` costs `Δ(A) = log Z_{2β}(Λ) − log Z_{2β}(A) − log Z_{2β}(A^c)`, and the mean of `Δ(A)` over the signs on the boundary of `A` is at least 0. In high dimension closed walls are few: at most `exp(C (log d / d) n)` of area `n` around a point. So it would be enough that a fixed wall is cheap, `Δ(A) ≤ δn`, with probability below `exp(−C (log d / d) n)`. *It breaks here:* on every scale `L` one expects some wall that costs far less than its area, about `L^θ` with `θ ≤ (d−1)/2`, against an area of at least `L^(d−1)`. Then the number of walls times the probability cannot be small. If this expectation is right (it is the common picture in physics, not a theorem), counting walls one by one fails for every law of the couplings.
2. **Carry the order over from the weights `Ẑ` or `Ẑ²`** with fact 2. With these weights there is order from dimension two on. *It breaks here:* `log E Ẑ²` grows like the volume, from the short closed loops alone, so the bound is empty beyond a fixed scale. Dividing the short loops out of `Ẑ` leaves loops of length at least `ℓ`, and in a cube of side `√ℓ` these contribute only a bounded amount *(heuristic)*. But then the weight is no longer one of the two that can be solved. In dimension two the same comparison would give order where none is expected, so it has to use the dimension.
3. **One point at a time** with facts 3 and 4, long-range couplings and `t` slightly above 1. *It breaks here:* where the spins near `0` are already ordered among themselves with overlap `q`, the factor in fact 4 is `ρ = t(1 − 2q)` to first order. In the mean-field model `q = (t−1)/2` to first order, so `ρ` is 1 to this order: no gain. It cannot be otherwise, because in dimension one the same argument would give order, and there is none. So one needs that the overlap near `0` stays small up to the critical point. That is where dimension above six should come in.
4. **Couplings that are often zero.** Let a share `p` of the bonds have couplings between 1 and 2 in size, the others none, with `p` slightly above the percolation threshold and temperature far below `p − p_c`. Up to the correlation length of percolation the spins on one cluster hold each other almost rigidly. *It breaks here:* beyond that length one is left with a spin glass of the same kind at low temperature, with loops that contradict each other as often as before. The small parameter is used up.
5. **The question in fact 5 by moving the weight `Ẑ^n` from `n = 0` to `n = 2`.** The derivative in `n` of the mean of `⟨s_0 s_x⟩²` under the normalised weight `Ẑ^n` is the covariance of `log Ẑ` and `⟨s_0 s_x⟩²`. If less contradiction among the couplings always went with larger squared correlations, this would be positive. *False:* join `0` and `x` by one bond of strength `a`, `a² > 1/3`, and beside it by a weak bond in series with two parallel bonds of strength close to 1. If the two parallel bonds agree, `Ẑ` is much larger, and the second way is open. If they contradict each other, it is closed. But a weak second way lowers the mean square: for small `ρ` it is `a² + (1 − a²)(1 − 3a²) ρ`. The sign of the long loop through both ways gives a positive term of the same order in `ρ`. That is why the two parallel bonds need strength close to 1: then the logarithm of `Ẑ` changes by a large amount when they contradict each other, and only this large factor makes the negative term win. So the covariance is negative at `n = 0`, although the inequality in fact 5 holds for this graph. A proof has to compare `n = 0` and `n = 2` directly.
6. **The question in fact 5 one point at a time, with the rest held fixed.** Let `0` have two bonds of strengths `u, w`, to `p` and `q`, and let the rest of the graph, with its couplings fixed, have the correlations `m = ⟨s_p s_q⟩`, `b = ⟨s_p s_x⟩`, `c = ⟨s_q s_x⟩`. With `A = u²b² + w²c²`, `M = u²w²m²`, `X = u²w² m b c` the inequality for this rest says `A M ≤ X (1 + M)`. *It breaks here:* it fails whenever `m b c < 0`, that is, when `p`, `q`, `x` contradict each other. So one has to average over the rest, and needs a lower bound for `E m b c`. The first candidate, `E m b c ≥ E m² c²`, is an equality on a path `p – q – x` but *false* on the triangle `p, q, x`: with strengths 0.99, 0.982, 0.99 for `pq`, `px`, `qx` the right side is 1.06 times the left side. Whether `E m b c ≥ 0` for every graph is open for us; the search found nothing against it on at most 5 points.

## The missing statement on road 3

This road is for Gaussian couplings of long finite range, not for neighbours only; an answer there would be the first in any finite dimension, but not yet the claim above. In dimension `d > 6`, up to the critical `t`: mean squares of products such as `E ⟨s_a s_b⟩² ⟨s_a s_c⟩²` are at most a constant times `Σ_w G(a,w) G(w,b) G(w,c)`, with `G` the largest value over all finite `Λ`. For percolation this is the tree graph inequality, and it follows from the inequality of van den Berg and Kesten. Here nothing takes its place so far. Even with it, one has to control the short interval of `t` between the values where the upper bound of fact 3 stops and the lower bound begins.

**Three paths.** (a) Test on small graphs which one-point inequalities are true, and prove the true ones (programs in `experiments/spin-glass-small-graphs-2026-12-17`). For the comparison in fact 5 the test on at most 5 points is done and found no counterexample; 6 points have not been tried. The one-step inequality `G_Λ(0,x) ≤ Σ_v τ_{0v} G_{Λ∖0}(v,x)`, with the term 1 for `v = x`, also survived the search with rounding on 4 and 5 points. What is missing is a proof that averages over the rest of the graph. *Killed by* a counterexample on a larger graph. (b) Prove the tree graph inequality by letting the endpoint walk with fact 3. *Killed if* the constant grows with the distance. (c) Replace fact 4 by its version for a whole cube in place of one point, as in the proofs for percolation without lace expansion (Duminil-Copin and Panis, arXiv:2410.03647). *Killed if* the lower bound on a cube loses a fixed factor per scale.
