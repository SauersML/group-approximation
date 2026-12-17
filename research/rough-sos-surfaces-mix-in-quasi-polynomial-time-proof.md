---
rg: 2
id: rough-sos-surfaces-mix-in-quasi-polynomial-time-proof
kind: route
title: "Explore from the edge until the boundary is exactly one level higher: a rough surface can climb in this way as far as needed, and so it forgets its start scale by scale"
target: rough-sos-surfaces-mix-in-quasi-polynomial-time
requires: []
---

**What we are least sure of.** The three quoted theorems (Q1), (Q2), (Q3). Their statements were read at the source, the proofs were not checked. In our own part: Lemma 3, where a region of any shape is used and not only a square.

**The idea.** Two copies of the surface, one started from the top and one from the bottom, should meet. It is enough that the lower one climbs, over a ring, above the upper one; this has a small probability, but one that is not too small, and it can be tried again and again. To climb, explore the surface from the edge as long as it has not touched the next level. What is left is a surface whose boundary is *exactly* one level higher. In a rough phase the exploration stays away from a given square with a fixed probability, since the mean height near the square fluctuates more than the edge can explain. Then repeat.

## 0. Setting

Integer heights on a finite `D ⊂ Z^2`, given heights outside, probability proportional to `exp(-β Σ|h_x-h_y|)` over the edges that meet `D`. `β > 0` is fixed. `P_D^a` is the law with height `a` outside. `Λ_m(z)` is the square of radius `m` around `z`, distances are in the maximum norm, and the *ring* of radius `m` around `z` is `Λ_m(z)∖Λ_(m-1)(z)`. `C, c > 0` depend on `β` only and may change. `ℓ = log L`, `H = ⌈ℓ^2⌉`, `M = 4H`, and `L` is large. The *walled* law has in addition all heights in `[-M,M]`. All these laws have the Markov property, grow with the boundary heights and satisfy the FKG inequality (the potential is convex). In the dynamics each height is drawn anew at rate 1 from its conditional law. The surface is *rough* at `β` if the variance of `h_0` under `P^0` in `Λ_n(0)` is unbounded in `n`.

**Quoted.**

* **(Q1)** P. Lammers, https://arxiv.org/abs/2211.14365 (version 4), Theorem 4: if the surface is rough, then in `Λ_n(0)` with boundary height 0 the mean of `h` over the ring of radius `m` has variance at least `T log(n/m)`, for `n ≥ 8000` and `1 ≤ m ≤ n/8`, with a constant `T > 0`. The theorem is stated for a class of potentials in which `β|k|` is named as an example.
* **(Q2)** The same paper, Lemma 4.1 with section 13.3: with boundary height 0, `E[h_xh_y] ≥ 0`, and it grows with the region.
* **(Q3)** Y. Peres and P. Winkler, https://arxiv.org/abs/1112.0603, Theorem 1.1: a monotone system with finitely many ordered values at each site starts from the top and is updated at a given or random sequence of single sites. If some of the updates are left out, the law gets stochastically higher.

**Theorem.** Let the surface be rough at `β`. Let `Λ = {1..L}^2` with boundary height 0 and heights in `{-n..n}`, `5ℓ^2 ≤ n ≤ L`. For large `L` the mixing time is at most `exp(ℓ^8)`.

## 1. Two bounds without walls

**Lemma 1 (the maximum).** Let `D` lie in a box of side `10L`, with boundary heights `≤ a`. Then `P(max h > a+H) ≤ exp(-cℓ^(3/2))`. The mirror image holds for the minimum.

*Proof.* By monotonicity let the boundary height be `a = 0`. We use
`(β/2)e^(-β|t|) = ∫_0^∞ (β^2/2) e^(-β^2v/2) (2πv)^(-1/2) e^(-t^2/(2v)) dv`.

*(a) Gradients.* For an edge `xy` let `q(j)` be the sum of the weights over all `h` with `h_x-h_y = j`, without the factor of this edge. It is a mixture of sums of `e^(-Q(h)/2)` over a coset of a lattice, `Q` a positive definite quadratic form. By Poisson summation the lattice itself gives the largest sum, so `q(j) ≤ q(0)`. Hence `P(h_x-h_y = j) ≤ e^(-β|j|)`, and `E e^(β|h_x-h_y|/2) ≤ C`.

*(b) Conductances.* Take the numbers `v_e` as additional variables. Given `h` they are independent, and `E[e^(β^2v_e/4) | h_x-h_y = t] = 2^(1/2) e^(β|t|(1-2^(-1/2)))`. As `1-2^(-1/2) < 1/2`, (a) gives `P(max v_e > u) ≤ CL^2e^(-cu)`.

*(c)* Given `v`, `h` is an integer Gaussian field with conductances `1/v_e`. Completing the square and Poisson summation give `E[e^(sh_x)|v] ≤ e^(s^2G/2)`, where `G` is the Green function at `x`, that is, the resistance from `x` to the outside. By Rayleigh's principle `G ≤ (max v_e)·Cℓ`. So `P(max h > t) ≤ CL^2e^(-cu) + CL^2e^(-t^2/(Cuℓ))`. Take `t = H` and `u = ℓ^(3/2)`. QED

**Lemma 2 (flows).** Let `D` be finite with boundary height 0, and `|η_e| ≤ β/2` for all edges. Then `E exp(Σ_e η_e ∇_e h) ≤ exp(C Σ_e η_e^2)`.

*Proof.* `Σ_k e^(-β|k|+ηk+ikθ) = sinh β/(cosh β - cos(θ-iη))`. The real part of `cos(θ-iη)` is `cos θ cosh η`, and `(cosh β-t)/(cosh β-t cosh η)` grows with `t = cos θ`. So the modulus is at most `c(η) = (cosh β-1)/(cosh β-cosh η)` times the value at `η = 0`, which is positive. The partition function is the integral of the product of these factors over all `(θ_e)` with divergence 0 at the sites of `D`. So the mean is at most `Π c(η_e)`. QED

*Use.* Let the boundary height be `b`. Let `f` be a flow that starts with mass `μ_x` at the sites `x` and ends outside `D`. Then `Σ_x μ_x(h_x-b) = Σ_e f_e∇_e h`, up to the choice of signs. So `E exp(s Σ_x μ_x(h_x-b)) ≤ exp(Cs^2 Σf_e^2)` as long as `|s| max|f_e| ≤ β/2`. We call `Σf_e^2` the energy.

## 2. The explored set

This exploration and (2.1) are due to Lammers (Definition 13.5 and Lemma 13.7 of the paper in (Q1)); for this weight they are short, and we give the proof.

Let `D` have boundary height exactly `a`. Given `h`, let each edge `xy` *touch* `a+1` with probability `exp(-β(|h_x-a-1|+|h_y-a-1|-|h_x-h_y|))`, independently. This is 1 if `a+1` lies between `h_x` and `h_y`, ends included. An edge is *open* if both ends are `≤ a` and it does not touch `a+1`. Let `𝒜` be the set of the sites of `D` that are joined to the complement of `D` by open edges.

**(2.1)** *Given `𝒜` and the heights on it, the surface on `D∖𝒜` has the law with boundary height exactly `a+1`.* Indeed, let `xy` be an edge from `𝒜` or the complement of `D` to a site `y` of `D∖𝒜`. It is not open, and `h_x ≤ a`. So it touches `a+1`: if `h_y ≥ a+1` this is certain, and if `h_y ≤ a` it is the only reason not to be open. The weight of the edge together with this event is `e^(-β|h_x-a-1|) e^(-β|h_y-a-1|)`. So `y` feels a neighbour of height `a+1`, and nothing else is known about `D∖𝒜`.

**(2.2)** *For every set `S` the event `𝒜 ∩ S = ∅` is increasing* in the heights and in independent uniform variables, one for each edge: an edge with both ends `≤ a` is open with probability `1-exp(-2β(a+1-max(h_x,h_y)))`, which falls when a height grows. So these events are positively correlated.

Both hold for the walled law too (if `a+1 ≤ M`), since the walls are conditions on single sites.

**Lemma 3 (a square is missed).** Let the surface be rough. There are `K`, `m_0` and `c_1 > 0`, depending on `β` only, such that the following holds. Let the complement of `D` be connected and infinite, let `z ∈ D` have distance `d ≥ Km_0` from it, and `m = ⌊d/K⌋`. Then under `P_D^a` the set `𝒜` does not meet `Λ_m(z)` with probability at least `c_1`.

*Proof.* Let `a = 0`, and let `X` be the mean of `h` over the ring of radius `m` around `z`.

*If the square is reached, then `X` is not large.* In this case `𝒜` contains a path from `Λ_m(z)` to distance `2m`. It meets every ring with radius between `m` and `2m`. The sites of the first ring that lie in `𝒜` have height `≤ 0`. From each of the others send its share of a unit mass outwards to a ring with radius uniform between `m` and `2m`, and then along that ring, always stopping at `𝒜`. Each edge carries at most `C/m`, so the energy is at most `C`. By (2.1) the boundary height around the rest is 1. So Lemma 2 gives, for `1 ≤ t ≤ cm`,
`P(X ≥ t and 𝒜 meets Λ_m(z)) ≤ exp(-(t-1)^2/C_1)`.

*Without this condition `X` is large with a fixed probability.* As `D` contains `Λ_(d-1)(z)`, (Q1) and (Q2) give `E X^2 ≥ c log K`. For the fourth moment send a flow from the ring outwards to a radius uniform between `d` and `2d`, and then along that ring, stopping at the complement of `D`. The complement meets each of these rings, since it is connected, infinite and has a site at distance `d`. The energy is at most `C log K`, and each edge carries at most `C/m`. So by Lemma 2 `E X^4 ≤ C(log K)^2`. By the inequality of Paley and Zygmund and by symmetry, `P(X ≥ t) ≥ c_0` for `t^2 = c log K`, where `c_0` does not depend on `K`.

Take `K` so large that `exp(-(t-1)^2/C_1) ≤ c_0/2`, and then `m_0` large. The square is missed with probability at least `c_0/2`. QED

## 3. Climbing as far as needed

**Lemma 4.** Let the surface be rough. Let `Q` be a box of side `s`, `C_2H ≤ s ≤ L`, and `Q'` the box with the same centre and half the side. Let `X` have the walled law on `Q` with any boundary heights in `[-M,M]`, and `Y` too. Then `P(X ≤ H on Q') ≥ e^(-CH^2)` and `P(Y ≥ 2H on Q') ≥ e^(-CH^2)`.

*Proof.* We treat `Y`; by monotonicity let its boundary height be `-M`. Between `Q` and `Q'` lie `k = 7H` disjoint concentric square rings of width `w = s/(4k)`. Let `λ_i` be the middle line of the `i`-th one, counted from outside.

*One step.* Let `D_i` be a region with boundary height exactly `a = -M+i-1` whose complement is connected and infinite. For `i = 1` it is `Q`; for `i > 1` it contains `λ_(i-1)` and its inside. Cover `λ_i` by at most `CKk` squares `Λ_j(z)` with `z ∈ λ_i` and `j = ⌊w/(4K)⌋`. Each `z` has distance at least `w/2-1` from the complement of `D_i`. So without walls `𝒜` misses each of these squares with probability at least `c_1`, by Lemma 3.

Put in the upper wall first, then the lower one. As `a+H ≤ M`, the condition that all heights are `≤ M` changes this probability by at most `exp(-cℓ^(3/2))`, by Lemma 1. The resulting law still satisfies FKG, and by (2.2) the condition that all heights are `≥ -M` only raises the probability. (In the other order Lemma 1 could not be used, because for `a = -M` the surface sits on the lower wall.) So in the walled law each square is missed with probability at least `c_1/2`, and by (2.2) all are missed with probability at least `(c_1/2)^(CKk)`.

If this happens, `𝒜` does not meet `λ_i`, and since it is joined to the complement of `D_i`, it does not reach the inside of `λ_i` either. Let `D_(i+1)` be the component of `D_i∖𝒜` that contains `λ_i` and its inside. By (2.1) its boundary height is exactly `a+1`. Its complement is connected, since every other component touches `𝒜` or the complement of `D_i`.

*All steps.* Explore one region after the other. All `k` steps succeed with probability at least `(c_1/2)^(CKk^2) ≥ e^(-CH^2)`. Then a region that contains `Q'` has boundary height `-M+7H = 3H`. By Lemma 1, with the walls put in as before, `Y ≥ 2H` there with probability at least 1/2. For `X` turn everything upside down and go from `M` to 0 in `4H` steps. QED

## 4. A curtain between two copies

Fix a grid of squares of side `ρ`, `C_3H ≤ ρ ≤ L`. For a square `S` let `W` be the block of `7×7` squares around it. Let `V ⊆ W` be a union of squares that contains `S`.

**Lemma 5.** Let `X, Y` be independent with walled laws on `V`, and suppose that their boundary heights satisfy `X ≤ Y` on `W∖V`; outside `W` they are arbitrary in `[-M,M]`. Then with probability at least `ε_1 = e^(-CH^2ℓ)` there is no nearest-neighbour path from outside `W` to `S` on which `X > Y`.

*Proof.* Let `λ` be the boundary of the square with the centre of `S` and side `4ρ`. It runs through the centres of the 16 squares of the second ring of squares around `S`. It suffices that `X ≤ Y` along `λ`. On `W∖V` this is given. Let `Σ ⊆ V` be one of the 16 squares. Cover the part of `λ` in `Σ` that has distance at least `C_2H` from the sides of `Σ` by the inner halves `Q'` of at most `Cℓ` boxes `Q ⊆ Σ`, with sides proportional to the distance from the two sides that `λ` crosses. By Lemma 4 `X ≤ H` on `Q'` with probability at least `e^(-CH^2)`, and `Y ≥ 2H` likewise. For the remaining at most `CH` sites use that a height is `0` with probability at least `e^(-CM)`, whatever its neighbours are, and ask for `X ≤ 0` and `Y ≥ 0`. All events for `X` are decreasing and all events for `Y` increasing. So by FKG and independence they occur together with probability at least `e^(-CH^2ℓ)`. QED

## 5. From one scale to the next

Let `𝒞_r` be the set of the unions of squares of the grid of side `r` in a `7×7` block. Let `T(r)` be the largest mixing time of the walled dynamics over all regions in `𝒞_r` and all boundary heights in `[-M,M]`. Let `U` be in `𝒞_(2ρ)`. Divide it into its squares `S_1, ..., S_p` of side `ρ`, `p ≤ 196`, in any order, and let `U_k = S_1 ∪ ... ∪ S_k`. *Step `k`* draws the heights in `V_k = (W_k ∩ U)∖U_(k-1)` anew from the walled equilibrium given the others, where `W_k` is the block around `S_k`. Note that `V_k` is in `𝒞_ρ`. A *sweep* `P` consists of the steps `1, ..., p`.

**Lemma 6.** For increasing `f` with values in `[0,1]`, `Pf(M) - Pf(-M) ≤ 1-ε`, where `ε = ε_1^196` and `M`, `-M` stand for the constant starts.

*Proof.* Let `X` start from the *top* and `Y` from the bottom. We couple them so that after step `k`, with probability at least `ε_1^k`, `X ≤ Y` on `U_k`. Suppose `X ≤ Y` on `U_(k-1)`. Outside `U` both have the same heights. So `X ≤ Y` on `W_k∖V_k`. Draw `X` and `Y` in `V_k` independently. Explore the set of the sites that are joined to the outside of `W_k` by a path with `X > Y`, together with its neighbours. If this set does not reach `S_k` (Lemma 5), then all neighbours of the unexplored part have `X ≤ Y`. So there, given what was explored, the law of `X` is below that of `Y`, and we can draw both anew with `X ≤ Y`. On the explored sites of `S_k` we have `X ≤ Y` too, and on `U_(k-1)` nothing has changed. After the last step `X ≤ Y` everywhere with probability at least `ε`, and then `f(X) ≤ f(Y)`. QED

`P` maps increasing functions to increasing functions, so `P^sf(M) - P^sf(-M) ≤ (1-ε)^s`.

**Lemma 7.** `T(2ρ) ≤ ε^(-3) T(ρ)` for `ρ ≥ C_3H`, and `T(C_3H) ≤ e^(CH^3)`. Hence `T(L) ≤ exp(CH^2ℓ^2 + CH^3) ≤ exp(Cℓ^6)`.

*Proof.* Start the single-site dynamics from the top. Cut the time into intervals of length `τ = T(ρ)·⌈log_2(1/δ)⌉`, assign them to the steps of `s` sweeps in order, and leave out all updates outside `V_k` during an interval of step `k`. By (Q3), applied to the random sequence of sites that ring, the true dynamics is stochastically below this one. By the choice of `τ` the law of the latter differs from `P^s` by at most `psδ`. The same holds from below. So in the monotone coupling the two extreme starts differ at time `psτ` with probability at most `|U|·2M·((1-ε)^s + 2psδ)`. Take `s = ⌈Cℓ/ε⌉` and `δ = ε^2`, and note that `ε` is smaller than every power of `1/L`. For the second bound: there are at most `CH^2` sites, and in one unit of time each rings exactly once and takes the height 0 with probability at least `e^(-CM)`, whatever the start was. QED

*(If the side is not a power of 2 times the smallest one, take the grid lines at the integer parts of `iL2^(-j)`. The sides of the squares then differ by at most 1.)*

## 6. Without walls

As in the work of S. Ganguly and R. Gheissari on the Ising model in the plane (https://arxiv.org/abs/2611.31180) we pass through a chain of equilibria, each a good start for the next. Let `Osc(f) = max f - min f`, and let `E(f) = Σ_v π(Var_v f)` be the Dirichlet form.

**Lemma 8.** Suppose `Var_π(f) ≤ αE(f) + δ Osc(f)^2` for all `f`, and `ν ≤ Bπ`. Then `||νP_t - π||_TV ≤ B(e^(-t/α) + δ^(1/2))`.

*Proof.* Let `f = dν/dπ` and `v(t) = Var_π(P_tf)`. As `Osc(P_tf) ≤ B`, `v' = -2E(P_tf) ≤ -(2/α)(v - δB^2)`. So `v(t) ≤ B^2(e^(-2t/α) + δ)`, and the distance is at most `v(t)^(1/2)/2`. QED

**Lemma 9.** Let `ξ` be a boundary function for `Λ` with values in `{b-1,b}`, `J` an interval of integers that contains `[b-M,b+M]`, and `π` the law with boundary `ξ` and heights in `J`. Then `π` satisfies the assumption of Lemma 8 with `α = CT(L)` and `δ = exp(-cℓ^(3/2))`.

*Proof.* Let `G` be the event that all heights are in `[b-M,b+M]`. By Lemma 1 `π(G^c) ≤ δ`. Given `G` this is a walled law, shifted by `b`, so its spectral gap is at least `c/T(L)`. Now `Var_π(f) ≤ Var(f|G) + π(G^c)Osc(f)^2`. The Dirichlet form of the walled dynamics is at most `C` times that of `π`: if all neighbours of a site are in `[b-M,b+M]`, the new height is there with probability at least `c`, and conditioning on an event of probability `q` increases a variance at most by the factor `1/q`. QED

*Proof of the theorem.* Let `X` be the dynamics with boundary height 0 and heights in `[-n,n]`, started from height `n`. Let `Y` have heights in `J = [-n, n+2M]` and a boundary height that sinks from `n+H` to 0, one level after the other and one boundary site at a time, each stage lasting `t_0 = CT(L)ℓ`. Let `Y` start from its first equilibrium. By Lemma 1 this is `≥ n` everywhere, except with probability `exp(-cℓ^(3/2))`. The lower walls of `X` and `Y` agree, and the upper wall and the boundary of `Y` are higher. So in the monotone coupling `X ≤ Y` is kept.

As `n ≥ M`, `J` contains `[b-M,b+M]` for `0 ≤ b ≤ n+H`, and Lemma 9 holds in every stage. (For the step from level `b` to `b-1` the boundary has values in `{b-1,b}`.) Two consecutive boundary functions differ by 1 at one site, so the density of one equilibrium with respect to the next is at most `e^(2β)`. There are at most `10L^2` stages. By Lemma 8 `Y` is at the end within `L^(-10)` of its equilibrium with boundary height 0. By Lemma 1 this is within `L^(-10)` of the one with heights in `[-n,n]`, which is symmetric. So `E X_t(v) ≤ L^(-7)` at the end. By symmetry the lowest start has mean at least `-L^(-7)`, and in the monotone coupling every other start lies between the two. So any two starts differ with probability at most `2L^(-5)`, and the mixing time is at most `10L^2t_0 ≤ exp(ℓ^8)`. QED

## Where the parts come from

The rough phase enters only through Lammers' theorem (Q1). Recursions over scales that use the censoring inequality are known for the Ising model in the plane, see E. Lubetzky, F. Martinelli, A. Sly and F. Toninelli, https://arxiv.org/abs/1012.1271. The chain of equilibria is that of Ganguly and Gheissari. The explored set of section 2, with the exact boundary behind it, is also Lammers'. What is put together here is its use for climbing many levels between two walls, and from there the mixing time.
