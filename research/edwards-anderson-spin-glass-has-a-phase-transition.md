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

   **Question.** Does this hold for every graph? See [the flip inequality](spin-glass-flip-inequality.md): a stronger statement for each pattern of flipped signs, proved there for graphs with at most two independent cycles, exact for all six bonds on 4 points, open in general.
6. **At low temperature neighbours are almost rigid, uniformly in the size.** Let the `J_e` be Gaussian with variance 1. On every finite graph and for every bond `e`

       1 − E⟨s_e⟩²  ≤  0.8/β,        hence       G(x,y)  ≥  1 − 0.8 |x − y|/β

   with `|x − y|` the number of bonds on a shortest way inside `Λ`. *Proof:* integration by parts gives `E J_e⟨s_e⟩ = β E(1 − ⟨s_e⟩²)`, and the left side is at most `E|J_e| = √(2/π) < 0.8`. For the second part take two copies `s, s'` with the same couplings and `q_x = s_x s'_x`; then `1 − G(x,y) = 2P(q_x ≠ q_y)`, and `q_x ≠ q_y` needs a change along the way. So a correlation length grows at least like `β`, in every dimension.
7. **Order is a sum over scales.** On the torus of side `2^k` let `q̄_j(x)` be the mean of `q` over the dyadic cube of side `2^j` that contains `x`, and `V_j` the mean of `(q̄_j(x) − q̄_(j+1)(x))²` over `x`, the two copies and the couplings. As `q_x² = 1` and the steps are orthogonal,

       (1/|Λ|) Σ_y G_Λ(0,y)  =  1 − V_0 − V_1 − … − V_(k−1).

   By fact 6, `V_j ≤ 0.8 d 2^(j+1)/β`. So the scales up to a small multiple of `β/d` cost little. *(Facts 6 and 7: by hand, by an AI agent, read by nobody; surely known in some form, not searched.)*

## Where the flip inequality leads

**Not to a transition.** It bounds the glass from above by a ferromagnet. Everything that follows from it alone is also true when all correlations of the glass vanish, so it cannot show order. Three hopes, and what becomes of them:

* *Monotone in the strength of every bond, so that lattices and dimensions can be compared?* **False.** A single bond with `tanh = 4/5` has `E⟨s_0 s_x⟩² = 0.64`. A second way beside it, with product `1/2`, lowers this to `0.5561`; with product `0.99` it is `0.916`. In general the second way of strength `p` changes `a²` by `(1 − a²)(1 − 3a²)p²` to lowest order. So more bonds, stronger bonds or a higher dimension do not raise the correlation by a general rule.
* *Comparison with a hierarchical lattice, where order is known?* Such a lattice comes from `Z^d` by removing bonds and joining points. By the same example neither step has a fixed direction.
* *Error bounds on road 3?* Yes, this is its one use: up to the critical temperature of the ferromagnet it bounds `G` by a correlation for which much more is known. The transition of the glass lies beyond that temperature, and there it says nothing.

## A road from low temperature

By fact 7 this chain gives order, in the strong sense of a mean over the torus:

1. The exact sum over scales. *Proved (fact 7).*
2. Small scales: the `V_j` with `2^j ≤ εβ/d` add up to at most `4ε`. *Proved (fact 6).*
3. **Open: for some `d` and some `β`, the `V_j` with `2^j > εβ/d` add up to at most `1/2`, for all sizes of the torus.**

In words: two copies with the same couplings rarely differ by a wall on scale `L`, and the more rarely the larger `L` is. In physics one expects `V_j` of order `2^(−θj)/β` with `θ > 0` from dimension three on and `θ < 0` in dimension two *(from memory)*. So step 3 has to use the dimension, and it must fail for `d = 1` and is expected to fail for `d = 2`. *Killed if* walls of all sizes have a probability that does not go to 0 in every dimension.

**A weaker aim on the same road.** Let `φ(S)` be the sum of `τ_{uv} G_S(0,u)` over the bonds `uv` that leave a finite set `S` around `0`. If at one temperature `φ(S) ≥ 1` for all cubes, then in a cube of side `L` some point of the surface has `G_S(0,u) ≥ c L^(−(d−1))`. So the correlations do not decay exponentially, although they do at high temperature: a transition in this weaker sense. *Open.* By fact 6, `φ` is huge for cubes of side up to a small multiple of `β/d`. This asks for no more than is needed if the one-step inequality `G_Λ(0,x) ≤ Σ_v τ_{0v} G_{Λ∖0}(v,x)` also holds with a set `S` in place of the point `0` (open, not tested): then `φ(S) < 1` for a single `S` already gives exponential decay.

## Attempts

1. **Count the walls between two copies.** Let `A` be the set where two copies agree. Given the couplings, `P(A)` is proportional to `Z_{2β}(A) Z_{2β}(A^c)`, so `A` costs `Δ(A) = log Z_{2β}(Λ) − log Z_{2β}(A) − log Z_{2β}(A^c)`, and the mean of `Δ(A)` over the signs on the boundary of `A` is at least 0. In high dimension closed walls are few: at most `exp(C (log d / d) n)` of area `n` around a point. So it would be enough that a fixed wall is cheap, `Δ(A) ≤ δn`, with probability below `exp(−C (log d / d) n)`. *It breaks here:* on every scale `L` one expects some wall that costs far less than its area, about `L^θ` with `θ ≤ (d−1)/2`, against an area of at least `L^(d−1)`. Then the number of walls times the probability cannot be small. If this expectation is right (it is the common picture in physics, not a theorem), counting walls one by one fails for every law of the couplings.
2. **Carry the order over from the weights `Ẑ` or `Ẑ²`** with fact 2. With these weights there is order from dimension two on. *It breaks here:* `log E Ẑ²` grows like the volume, from the short closed loops alone, so the bound is empty beyond a fixed scale. Dividing the short loops out of `Ẑ` leaves loops of length at least `ℓ`, and in a cube of side `√ℓ` these contribute only a bounded amount *(heuristic)*. But then the weight is no longer one of the two that can be solved. In dimension two the same comparison would give order where none is expected, so it has to use the dimension.
3. **One point at a time** with facts 3 and 4, long-range couplings and `t` slightly above 1. *It breaks here:* where the spins near `0` are already ordered among themselves with overlap `q`, the factor in fact 4 is `ρ = t(1 − 2q)` to first order. In the mean-field model `q = (t−1)/2` to first order, so `ρ` is 1 to this order: no gain. It cannot be otherwise, because in dimension one the same argument would give order, and there is none. So one needs that the overlap near `0` stays small up to the critical point. That is where dimension above six should come in.
4. **Couplings that are often zero.** Let a share `p` of the bonds have couplings between 1 and 2 in size, the others none, with `p` slightly above the percolation threshold and temperature far below `p − p_c`. Up to the correlation length of percolation the spins on one cluster hold each other almost rigidly. *It breaks here:* beyond that length one is left with a spin glass of the same kind at low temperature, with loops that contradict each other as often as before. The small parameter is used up.
5. to 9. These concern the inequality in fact 5; they are on [its own page](spin-glass-flip-inequality.md).
10. **Step 3 of the low temperature road from the density of walls.** By fact 6 at most a share `0.4/β` of all bonds has different `q` at its ends. A cube of side `L` in which `q` has about as many plus as minus signs contains at least `c L^(d−1)` such bonds. So this has probability at most `C L/β`. *It breaks here:* the bound grows with `L`, as in dimension one, where it gives the right order. The density of the walls alone does not know that large walls are rarer than small ones. One needs a quantity that lives on scale `L`: for instance that the free energy of a wall across a cube of side `L` is of order 1 with a probability that falls like a power of `L`.

## The missing statement on road 3

This road is for Gaussian couplings of long finite range, not for neighbours only; an answer there would be the first in any finite dimension, but not yet the claim above. In dimension `d > 6`, up to the critical `t`: mean squares of products such as `E ⟨s_a s_b⟩² ⟨s_a s_c⟩²` are at most a constant times `Σ_w G(a,w) G(w,b) G(w,c)`, with `G` the largest value over all finite `Λ`. For percolation this is the tree graph inequality, and it follows from the inequality of van den Berg and Kesten. Here nothing takes its place so far. Even with it, one has to control the short interval of `t` between the values where the upper bound of fact 3 stops and the lower bound begins.

**Paths.** (a) An upper bound by a ferromagnet, for the errors: [the flip inequality](spin-glass-flip-inequality.md). *Killed by* a counterexample on a larger graph. (b) Prove the tree graph inequality by letting the endpoint walk with fact 3. *Killed if* the constant grows with the distance. (c) Replace fact 4 by its version for a whole cube in place of one point, as in the proofs for percolation without lace expansion (Duminil-Copin and Panis, arXiv:2410.03647). *Killed if* the lower bound on a cube loses a fixed factor per scale.
