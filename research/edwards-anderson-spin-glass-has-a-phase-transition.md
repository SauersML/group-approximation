---
rg: 2
id: edwards-anderson-spin-glass-has-a-phase-transition
kind: claim
root: true
title: "The Edwards-Anderson spin glass on Z^d has a phase transition at positive temperature in some finite dimension"
---

**OPEN (looked up on 2026-12-17, once more on 2026-12-18).** No proof is known in any finite dimension, for any symmetric law of independent couplings. What we looked at: two web searches, one arXiv query for the model in mathematical physics (56 papers, the newest from 23 November 2026), and a list of the titles of OpenAI's manuscripts. Not looked at: the collections of DeepMind and Anthropic, MathOverflow, zbMATH.

**In plain words.** Take a grid of small magnets. Between any two neighbours a coin decides whether they want to point the same way or opposite ways. Not all wishes can be met at once. When it gets cold, do the magnets freeze into a fixed random-looking pattern, or do they keep forgetting each other at long distance? In three dimensions simulations say that they freeze. A proof is missing even in dimension one million.

## Statement

`Λ` is a finite set of points of `Z^d`. Every pair of neighbours `e` carries a coupling `J_e`; the `J_e` are independent with the same symmetric law, not constantly 0. Spins `s_x = ±1` have the Gibbs law with weight `exp(β Σ_e J_e s_e)`, `s_e = s_x s_y` for `e = {x,y}`. `⟨·⟩` is its mean for given couplings, `E` the mean over the couplings, and `G_Λ(x,y) = E ⟨s_x s_y⟩²`.

**Claim, weak form.** For some `d`, some law and some `β < ∞`: `sup_Λ Σ_y G_Λ(0,y) = ∞`.

**Claim, strong form.** For some `d`, some law and some `β < ∞`: `G_Λ(x,y) ≥ c > 0` for all `x, y` deep inside all large cubes `Λ`.

The square is needed: `E ⟨s_x s_y⟩ = 0` for `x ≠ y`, because the signs of all couplings at `x` can be flipped.

## Who asked, and what is known

* The model is from Edwards and Anderson, *Theory of spin glasses*, J. Phys. F 5 (1975) *(from memory)*. Newman and Stein name the existence of a transition, and the number of ground states and Gibbs states, as open in several papers; [arXiv:2407.17506](https://arxiv.org/abs/2407.17506) (2024) says that no rigorous argument for a transition in `d ≥ 3` exists *(as found by a web search, not read)*.
* Pei, [arXiv:2609.22301](https://arxiv.org/abs/2609.22301) (September 2026): in the two-replica representation of Chayes, Machta and Redner the "blue" bonds percolate in high dimension. An imbalance between the two blue densities would give spin glass order; the abstract ends "Proving imbalance remains open."
* Pei, [arXiv:2609.38220](https://arxiv.org/abs/2609.38220) (27 September 2026): order at positive temperature on hierarchical lattices with at least 3 or 4 branches, among them the Migdal-Kadanoff lattice of `Z^3`. By its abstract, Collet and Eckmann (1984) had this for more than `10^18` branches. By its Section 1.1, order at positive temperature outside mean-field models is also proved on the Bethe lattice with boundary fields and on expander graphs *(as reported by another AI agent, not read by us)*. Okuyama and Ohzeki, [arXiv:2610.32291](https://arxiv.org/abs/2610.32291) (October 2026): for independent Gaussian couplings, on which of these lattices there is order at positive temperature. There two ends are joined by a renormalisation in one variable, the effective coupling; `Z^d` has no such variable.
* Franz and Toninelli, [arXiv:cond-mat/0404132](https://arxiv.org/abs/cond-mat/0404132): couplings of long finite range look locally like the mean-field model. This does not give order at large distance.
* **The dimension to infinity after the volume.** Aronow and Lopatto, [Hexagon 2610.00155](https://hexagonmath.org/abs/2610.00155) (October 2026): for neighbours only, the free energy on the torus tends to the mean-field formula as `d → ∞`, uniformly in the side length. Goel, [doi:10.5281/zenodo.25367099](https://doi.org/10.5281/zenodo.25367099) (17 December 2026, one day old when we saw it, made mostly by AI models, proof not checked by us): the same for general graphs; and for couplings of fixed range 3 or more, for example with variances `½(S² + S³)`, `S` the step of the simple random walk, the overlaps near a point tend to those of the mean-field model with replica symmetry breaking for all `β > 1`. *This does not answer the question here:* the mean of `⟨s_0 s_x⟩²` is controlled for points at a bounded distance while `d → ∞`, not at large distance for one `d`. Goel says so ("such local mean-field behavior does not by itself imply long-range order") and lists the case of one large `d` as open (Question 7.4). *(Introduction, main theorems and Section 7 read.)*
* Chatterjee, [arXiv:2301.04112](https://arxiv.org/abs/2301.04112): about ground states only ("In this paper, we will only consider the zero temperature model"), Gaussian couplings, boxes in every dimension. If a share `p` of the couplings is new, the mean square of the site overlap of the old and the new ground state is at most `C(d)/(pL)^d` for free or periodic boundary. With probability close to 1 some set with between 1/4 and 3/4 of all points can be flipped at a cost of `L^(−1/2+o(1))` for each bond of its boundary. Whether there are several ground states in infinite volume, and what happens at positive temperature, is left open there. *(The statements were read, not the proofs.)* The first result holds at every temperature, see fact 9; so it cannot tell whether there is a transition.
* Pei and Di Ventra, [arXiv:2105.01188](https://arxiv.org/abs/2105.01188) (2021), claimed a transition in every `d ≥ 2`; the paper was withdrawn.

*(Abstracts only, except where it says so; none of these papers was read in full.)*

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

   `V_0 + … + V_j` is the mean of `1 − G(x,y)` over all pairs in a cube of side `n = 2^(j+1)`. The mean distance of a pair is at most `dn/3`, so by fact 6 this sum is at most `0.27 dn/β`: the scales up to a small multiple of `β/d` cost little. *(Facts 6 and 7: by hand, by an AI agent, checked by a second one, who also found the sum in this sharper form; surely known in some form.)*
8. **A near tie of two states on a whole block is rare.** Let `B` be a set of bonds with Gaussian couplings `J_e = ρJ¹_e + √t J²_e`, `ρ² + t = 1`, with `J¹, J²` independent. Let `u_e = ±1` be any signs, random or not, such that `J²` is independent of `u`, `J¹` and all other couplings together, and let `O = Σ_(e in B) u_e s_e`. Then

       E ( ⟨O²⟩ − ⟨O⟩² )  ≤  0.8 |B|^(3/2) / (β√t).

   *Proof:* integration by parts in the direction `u` gives `E (Σ u_e J²_e) ⟨O⟩ = β√t E(⟨O²⟩ − ⟨O⟩²)`, and the left side is at most `0.8 |B|^(1/2) · |B|`. For one bond this is fact 6. An example for `u` is a third copy `s̃` for couplings in which `J²` is replaced by an independent `J³`. *(Found by a second AI agent, checked by the first. A statement of this kind for the overlap of all bonds is known: [arXiv:1409.2133](https://arxiv.org/abs/1409.2133), as found by a web search, not read.)*

9. **A share `t` of new couplings destroys the site overlap on lengths beyond `1/t`, at every temperature.** Let `J` and `J'` be Gaussian couplings on any finite graph, with correlation `1 − t` on every bond and independent otherwise. For any two temperatures and all `x, y`

       | E ⟨s_x s_y⟩_J ⟨s_x s_y⟩_J' |  ≤  (1 − t)^|x−y|.

   So for a copy `s` with `J`, a copy `u` with `J'` and a cube of side `L`, the mean square of the overlap of `s` and `u` on the cube is at most `C(d)/(tL)^d`. *Proof:* expand `⟨s_x s_y⟩` in products of Hermite polynomials of the couplings. If the bonds that occur in a product do not join `x` to `y`, let `A` be the set of points they join to `x`, and flip the signs of all couplings on the boundary of `A`: the product and the law of the couplings stay, `⟨s_x s_y⟩` changes sign, so the coefficient is 0. Every other product has degree at least `|x − y|`, and passing from `J` to `J'` multiplies it by `(1 − t)` to the power of its degree. ∎ *(The argument is Chatterjee's for ground states, [arXiv:2301.04112](https://arxiv.org/abs/2301.04112), Lemma 1; Chen, Kim and Sen, [arXiv:2404.09409](https://arxiv.org/abs/2404.09409), use it for related models. Checked with fractions for couplings `±J` on three small graphs.)*

10. **A near tie along a wall is rare, measured by the size of the wall alone.** Let `J` and `J'` be Gaussian couplings of variance 1 on a finite graph with a common part of variance `1 − t` and independent parts of variance `t`. Take two copies `s, s'` for `J` and two copies `u, u'` for `J'`. On a set `B` of bonds let `w_e = (s_e − s'_e)/2`; this is `s_e` on the wall `W` between `s` and `s'` and 0 elsewhere. In the same way `v_e = (u_e − u'_e)/2` with wall `V`. Then, given `u, u'`,

        mean of (Σ_e v_e w_e)²  ≤  0.4 |V|^(3/2) / (β√t).

    *Proof:* `v` does not depend on the independent part of `J`. In the proof of fact 8 put `v` in place of `u`, so `O = Σ v_e s_e`. Now `|O| ≤ |V|`, and the sum of the fresh couplings against `v` has variance `|V|`, so `E(⟨O²⟩ − ⟨O⟩²) ≤ 0.8 |V|^(3/2)/(β√t)`. With a second copy `s'` the left side is half the mean of `(2 Σ v_e w_e)²`. ∎ *(By hand, read by a second agent and found correct. Checked on one bond, a square and all bonds on 4 points, spins summed completely, 100,000 samples of the couplings, `wall_check.c`; for one bond and `t = 1` it is nearly an equality.)*

## Where the flip inequality leads

**Not to a transition.** It bounds the glass from above by a ferromagnet. Everything that follows from it alone is also true when all correlations of the glass vanish, so it cannot show order. Three hopes, and what becomes of them:

* *Monotone in the strength of every bond, so that lattices and dimensions can be compared?* **False.** A single bond with `tanh = 4/5` has `E⟨s_0 s_x⟩² = 0.64`. A second way beside it, with product `1/2`, lowers this to `0.5561`; with product `0.99` it is `0.916`. In general the second way of strength `p` changes `a²` by `(1 − a²)(1 − 3a²)p²` to lowest order. So more bonds, stronger bonds or a higher dimension do not raise the correlation by a general rule.
* *Comparison with a hierarchical lattice, where order is known?* Such a lattice comes from `Z^d` by removing bonds and joining points. By the same example neither step has a fixed direction.
* *Error bounds on road 3?* Yes, this is its one use: up to the critical temperature of the ferromagnet it bounds `G` by a correlation for which much more is known. The transition of the glass lies beyond that temperature, and there it says nothing.

## A road from low temperature

By fact 7 this chain gives order, in the strong sense of a mean over the torus:

1. The exact sum over scales. *Proved (fact 7).*
2. Small scales: the `V_j` with `2^j ≤ εβ/d` add up to at most `0.54ε`. *Proved (facts 6 and 7).*
3. **Open: for some `d` and some `β`, the `V_j` with `2^j > εβ/d` add up to at most `1/2`, for all sizes of the torus.**

In words: two copies with the same couplings rarely differ by a wall on scale `L`, and the more rarely the larger `L` is. In physics one expects `V_j` of order `2^(−θj)/β` with `θ > 0` from dimension three on and `θ < 0` in dimension two *(from memory)*. So step 3 has to use the dimension, and it must fail for `d = 1` and is expected to fail for `d = 2`. *Killed if* walls of all sizes have a probability that does not go to 0 in every dimension.

**A way to step 3 through fact 8** *(by a second AI agent, by hand; the first one checked the exponents)*. Let two copies `s, s'` differ on scale `L`: in some cube of side `L` the signs `q_x = s_x s'_x` are plus and minus in comparable shares. Their wall `W` has at least `c L^(d−1)` bonds. With the third copy `s̃` of fact 8 the two values of `O` differ by `2 Σ_W s̃_e s_e`.

* **Open, H_b:** for `t = L^(−b)`, and given that `s` and `s'` differ on scale `L`, this sum has size at least `c L^(d−1)` with probability at least `c`.
* *If H_b holds for some `b < d − 4`,* fact 8 gives: `s` and `s'` differ on scale `L` with probability at most `C L^(2 − (d−b)/2)/β`. This is a power of `1/L`, and step 3 follows for large `β`, up to small powers for the word "comparable".

The gain is that H_b is needed only with a fixed positive probability, and what comes out falls like a power of `L`. In words, H_b says: after a small change of the couplings a third copy still sides with `s` or with `s'` along the wall. It uses the dimension, and gives nothing for `d ≤ 4`. *Killed if* the third copy changes sides many times along a typical wall for every such `b`. **For `b < 1` this is to be expected:** by fact 9 the third copy then has overlap close to 0 with `s` and with `s'` on every cube of side `L`, and on all cubes much larger than `L^b`. This is no proof, because the sum over the wall only asks for neighbours. But it leaves `1 ≤ b < d − 4`, so `d ≥ 6`, if one only knows that a wall has at least `c L^(d−1)` bonds. If walls are rougher, with `L^D` bonds, and the sum in H_b is of that size, the same computation leaves `1 ≤ b < 4D − 3d`; in dimension five this needs `D > 4`. So a change of the couplings that shrinks at least like `1/L` escapes Chatterjee's theorem. Whether H_b then holds is open. If walls have about `L^D` bonds and cost about `L^θ`, the usual picture of chaos leaves room only for `θ > (3/2)(d − D)` *(heuristic)*.

**A better way: count the walls instead of following a third copy.** Let `A` be the event that `s` and `s'` differ on scale `L` in a cube `B` of side `L`; then `|W| ≥ c L^(d−1)`. Let `a = w/|W|^(1/2)` be the unit vector of the wall. Fix the common part `J¹` of the couplings and put

    K = E[ a aᵀ 1_A | J¹ ],      p = tr K = P(A | J¹),      M = p² / tr K²  ≥ 1     (M = 1 where p = 0).

`M` is the effective number of different walls that the independent part of the couplings and the temperature can still choose from: it is 1 if there is only one wall, and `m` if there are `m` equally likely ones without common bonds. With `ε = 0.8/(β √t (c L^(d−1))^(1/2))`, for every `m ≥ 1`,

    P(A)  ≤  ε m / P(M ≤ m | A)².

*Proof.* Given `J¹` the unit vectors `a` of `(s,s')` and `a'` of `(u,u')` are independent with the same law, so `E p²/M = E tr K²` is the mean of `(a·a')²` on both events. By symmetry this is at most twice the part with `|V| ≤ |W|`, and there `(a·a')² ≤ (v·w)²/|V|²`. By fact 10 it is at most `ε P(A)`. As `M` depends on `J¹` only, `P(A, M ≤ m)² = (E p 1_(M≤m))² ≤ E p² 1_(M≤m) ≤ m ε P(A)`. ∎ *(First version with the mean of `M` by one AI agent; checked, and brought into this sharper form, by a second one, whose addition was checked by the first.)*

* **Open, H\*_b:** for `t = L^(−b)`, `P(M ≤ C L^m | A) ≥ c`, with some `m ≥ 0` and `m + b/2 < (d−1)/2`, and constants that depend neither on `β` nor on the size of the torus.
* *If H\*_b holds in some dimension,* walls on scale `L` have probability at most `C' L^(m + b/2 − (d−1)/2)/β`, and step 3 follows for large `β`, up to small powers for the word "comparable".
* *The share `t` has to shrink:* for fixed `t` the count is too large, see attempt 14, and fact 9 suggests `b ≥ 1`. With `m = 0` this leaves `1 ≤ b < d − 1`, that is `d ≥ 3`, against `b < d − 4` for H_b.
* *Is it reasonable?* In the usual picture walls have `L^D` bonds and cost about `L^θ`, and a wall survives the change of the couplings as long as `t` is at most about `L^(−(D−2θ))`. There one expects `M` of order 1, and with `|W|` about `L^D` in place of the lower bound this gives back exactly `L^(−θ)/β` *(heuristic)*. So nothing is lost in fact 10, but H\*_b with the lower bound `L^(d−1)` needs `D − 2θ < d − 1`. In dimension two it should fail, since `θ < 0` is expected there; in dimension one it cannot hold.
* *Warning:* by attempt 15 this hypothesis is about as strong as the statement that it is meant to prove. It needs an input that knows the dimension.
* *Killed if* for every `b < d − 1` the number `M` is at least `L^((d−1−b)/2)` in every dimension.

**The same idea in an easier model.** *(This side road is not followed any further.)* `2^k` spins; two neighbouring blocks `B_1, B_2` of `n = 2^j` spins are joined by independent Gaussian couplings of variance `n^(−α)` between all pairs, `1 < α < 2`, for every `j` (the hierarchical model of Dyson with random signs). There are no walls. For `a ⊂ B_1`, `b ⊂ B_2` with `m` spins each let `R_a(u,s)` be the mean of `u_x s_x` over `a`. If `u` does not depend on the couplings between `B_1` and `B_2`, for instance a copy for which exactly these are drawn anew, then fact 8 with `t = 1` gives

    E Var( R_a(u,s) R_b(u,s) )  ≤  0.8 n^(α/2)/(β m),

a power of `1/n` for `m = n^(1−δ)` with `δ < 1 − α/2`. So two copies have the same relative sign of `a` and `b`, measured against `u`, except with probability at most `0.4 n^(α/2)/(β m κ⁴)` or where one of the four overlaps with `u` is below `κ` in size.

* **Open, and perhaps false for `α < 4/3`, overlap on small blocks:** for blocks `a` of `n^(1−δ)` spins and this `u`, `|R_a(u,s)| ≤ κ_n` has probability at most `n^(−η)`, for some `δ, η > 0` and a `κ_n` that falls slowly enough.
* *Why one may doubt:* for `1 < α < 4/3` physicists expect many states that differ on all scales, as in the mean-field model *(from memory)*. New couplings at the top may then select another state, and `u` is lost on small blocks too.
* *Why one may hope:* the other half acts on `a` with energy about `m^(1/2) n^((1−α)/2)`, while turning over a half of `a` costs about `m^(1−α/2)`. The quotient is `(m/n)^((α−1)/2)`. *(Heuristic.)*
* *What this leaves open even then:* the sizes of the overlaps of two copies in `B_1` and `B_2` must agree as well, not only the signs.

In the literature we found no proof of a transition in this model for couplings with mean 0. The closest result found is Okuyama and Ohzeki, [arXiv:2604.07130](https://arxiv.org/abs/2604.07130): order on the Nishimori line for `1 < α < 3/2`, where the couplings have a positive mean tied to their variance. They compare the joined blocks with two separate, strengthened ones; the loss per level is about `n^(−(3/2−α))`, from the fluctuation of the free energy of a half. For mean 0 they write that there are "no mathematically rigorous results" on a transition of the chain. For the chain with such couplings at distance `n`, the expectation of a transition for `1 < α < 2` goes back to Kotliar, Anderson and Stein. *(Two searches; of 2604.07130 the statements and the plan of the proof were read.)*

**A weaker aim on the same road.** Let `φ(S)` be the sum of `τ_{uv} G_S(0,u)` over the bonds `uv` that leave a finite set `S` around `0`. If at one temperature `φ(S) ≥ 1` for all cubes, then in a cube of side `L` some point of the surface has `G_S(0,u) ≥ c L^(−(d−1))`. So the correlations do not decay exponentially, although they do at high temperature: a transition in this weaker sense. *Open.* By fact 6, `φ` is huge for cubes of side up to a small multiple of `β/d`. This asks for no more than is needed if the one-step inequality `G_Λ(0,x) ≤ Σ_v τ_{0v} G_{Λ∖0}(v,x)` also holds with a set `S` in place of the point `0` (open, not tested): then `φ(S) < 1` for a single `S` already gives exponential decay.

## Attempts

1. **Count the walls between two copies.** Let `A` be the set where two copies agree. Given the couplings, `P(A)` is proportional to `Z_{2β}(A) Z_{2β}(A^c)`, so `A` costs `Δ(A) = log Z_{2β}(Λ) − log Z_{2β}(A) − log Z_{2β}(A^c)`, and the mean of `Δ(A)` over the signs on the boundary of `A` is at least 0. In high dimension closed walls are few: at most `exp(C (log d / d) n)` of area `n` around a point. So it would be enough that a fixed wall is cheap, `Δ(A) ≤ δn`, with probability below `exp(−C (log d / d) n)`. *It breaks here:* on every scale `L` one expects some wall that costs far less than its area, about `L^θ` with `θ ≤ (d−1)/2`, against an area of at least `L^(d−1)`. Then the number of walls times the probability cannot be small. If this expectation is right (it is the common picture in physics; for ground states Chatterjee's theorem above proves that some large set costs only `L^(−1/2+o(1))` per bond of its wall), counting walls one by one fails for every law of the couplings.
2. **Carry the order over from the weights `Ẑ` or `Ẑ²`** with fact 2. With these weights there is order from dimension two on. *It breaks here:* `log E Ẑ²` grows like the volume, from the short closed loops alone, so the bound is empty beyond a fixed scale. Dividing the short loops out of `Ẑ` leaves loops of length at least `ℓ`, and in a cube of side `√ℓ` these contribute only a bounded amount *(heuristic)*. But then the weight is no longer one of the two that can be solved. In dimension two the same comparison would give order where none is expected, so it has to use the dimension.
3. **One point at a time** with facts 3 and 4, long-range couplings and `t` slightly above 1. *It breaks here:* where the spins near `0` are already ordered among themselves with overlap `q`, the factor in fact 4 is `ρ = t(1 − 2q)` to first order. In the mean-field model `q = (t−1)/2` to first order, so `ρ` is 1 to this order: no gain. It cannot be otherwise, because in dimension one the same argument would give order, and there is none. So one needs that the overlap near `0` stays small up to the critical point. That is where dimension above six should come in.
4. **Couplings that are often zero.** Let a share `p` of the bonds have couplings between 1 and 2 in size, the others none, with `p` slightly above the percolation threshold and temperature far below `p − p_c`. Up to the correlation length of percolation the spins on one cluster hold each other almost rigidly. *It breaks here:* beyond that length one is left with a spin glass of the same kind at low temperature, with loops that contradict each other as often as before. The small parameter is used up.
5. to 9. These concern the inequality in fact 5; they are on [its own page](spin-glass-flip-inequality.md).
10. **Step 3 of the low temperature road from the density of walls.** By fact 6 at most a share `0.4/β` of all bonds has different `q` at its ends. A cube of side `L` in which `q` has about as many plus as minus signs contains at least `c L^(d−1)` such bonds. So this has probability at most `C L/β`. *It breaks here:* the bound grows with `L`, as in dimension one, where it gives the right order. The density of the walls alone does not know that large walls are rarer than small ones. One needs a quantity that lives on scale `L`: for instance that the free energy of a wall across a cube of side `L` is of order 1 with a probability that falls like a power of `L`.

11. **H with `t` fixed.** Then fact 8 is strongest. *It is expected to break here:* a fixed share of new couplings changes the preferred side on every large scale, so the third copy sides with `s` on some pieces of the wall and with `s'` on others, and the sum over the wall cancels. By fact 9 the third copy has site overlap close to 0 with both copies on every cube much larger than `1/t`. The bond overlap stays positive under any change (Chatterjee, [arXiv:0907.3381](https://arxiv.org/abs/0907.3381)), but on the few bonds of a wall this says nothing. For very small `t`, at most `L^(−(d−1))`, H is harmless, but then the bound grows with `L`. So `t` has to fall with `L`, neither too fast nor too slowly, and the energy of a wall has to enter.

12. This one concerns the inequality in fact 5; it is on [its own page](spin-glass-flip-inequality.md).
13. **H_b by induction over the scales.** For Gaussian couplings and `f = ⟨s_x s_y⟩`, the mean of `f(J) f(J')` in fact 9 is `Σ_n c_n² (1 − t)^|n|` with the Hermite coefficients `c_n` of `f`. This is convex in `t`, so it is at least

        G(x,y) − t I,        I = β² Σ_e E ( ⟨s_x s_y s_e⟩ − ⟨s_x s_y⟩⟨s_e⟩ )².

    So the third copy follows `s` between `x` and `y` as long as `t I` is small *(proved)*. If a wall on scale `L` has `L^D` bonds and appears with probability about `L^(−ρ)`, then `I` is about `β² L^(D−ρ)` *(heuristic)*, and `t = L^(−b)` with `b` just above `D − ρ` is allowed. Fact 8 then gives back a probability `L^(−ρ')` with `ρ' = 2D − 3d/2 − b/2 = ρ/2 − (3/2)(d − D)`. *It breaks here:* `ρ' < ρ` for every `ρ ≥ 0`, because `D < d`; every round loses, and the induction does not close. With the limit `b = D − 2θ` that the usual picture gives for chaos, fact 8 returns `θ − (3/2)(d − D)`, again with the same loss. The loss comes from the factor `|B|^(3/2)` in fact 8: it counts all bonds of the cube, not only those of the wall. *Repaired by fact 10:* the wall of two other copies, for couplings with the share `t` drawn anew, can be put into fact 8, so only its own bonds count. What is needed then is H\*_b above, a count of walls.

14. **The count of walls with a fixed share `t`,** say `t = 1/2`: is the mean of `M` at most `C L^m` with `m < (d−1)/2`? *It breaks here: false at `t = 1`.* Let `B` be the whole torus and `A` invariant under its symmetries. Then `K` is not random. For two bonds `e ≠ f` some point lies in `e` and not in `f`. Flip all couplings and both spins at this point: the law, `A` and `|W|` stay, and `w_e w_f` changes sign. So `K` is diagonal, by symmetry a multiple of the identity, and `M` is exactly the number of bonds, `d L^d`. For fixed `t < 1` the same is to be expected *(heuristic)*: `E tr K²` is the sum over the Hermite degrees `n` of `(1 − t)^n` times the part of degree `n` of `E[a aᵀ 1_A | J]`, squared. The degree 0 gives only `P(A)²/(d L^d)`, and all degrees above `C log L` together give less than any chosen power of `1/L`. So walls on scale `L` would have to be visible to polynomials of degree about `log L` in the couplings. An earlier version of this page expected `M` of order `L^(D/2−θ)` for fixed `t`; that was wrong. *(Found by the second AI agent.)*

15. **H\*_b by induction over the scales.** *(Heuristic computation, by hand.)* `M` is of order 1 as long as the same few states stay lowest while the share `t` of the couplings changes; that a near tie survives is not needed. Suppose walls on scale `L` appear with probability about `L^(−ρ)/β`. Then two states that differ on scale `L` have an energy difference below 1 with probability about `L^(−ρ)`. The change of the couplings moves this difference by about `√t L^(D/2)`, if walls have `L^D` bonds. So another state takes over with probability about `√t L^(D/2−ρ)`, and this is small for `t = L^(−b)` with `b > D − 2ρ`. Fact 10, with `L^D` for the size of the wall, then returns the exponent `(D − b)/2`, which is `ρ` again. *It breaks here:* one gets back what one puts in, for every `ρ`, also for `ρ = 0`, and nothing in the computation knows the dimension. With the proved lower bound `L^(d−1)` for the size of a wall it is worse, `ρ − (D − d + 1)/2`. This repairs the loss of attempt 13, but there is no gain that could start the induction. *What is missing:* a reason, coming from the dimension, why a large wall costs more than a small one.

## The missing statement on road 3

This road is for Gaussian couplings of long finite range, not for neighbours only; an answer there would be the first in any finite dimension, but not yet the claim above. In dimension `d > 6`, up to the critical `t`: mean squares of products such as `E ⟨s_a s_b⟩² ⟨s_a s_c⟩²` are at most a constant times `Σ_w G(a,w) G(w,b) G(w,c)`, with `G` the largest value over all finite `Λ`. For percolation this is the tree graph inequality, and it follows from the inequality of van den Berg and Kesten. Here nothing takes its place so far. Even with it, one has to control the short interval of `t` between the values where the upper bound of fact 3 stops and the lower bound begins.

**Paths.** (a) An upper bound by a ferromagnet, for the errors: [the flip inequality](spin-glass-flip-inequality.md). *Killed by* a counterexample on a larger graph. (b) Prove the tree graph inequality by letting the endpoint walk with fact 3. *Killed if* the constant grows with the distance. (c) Replace fact 4 by its version for a whole cube in place of one point, as in the proofs for percolation without lace expansion (Duminil-Copin and Panis, arXiv:2410.03647). *Killed if* the lower bound on a cube loses a fixed factor per scale.
