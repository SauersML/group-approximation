---
rg: 2
id: cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof
kind: route
title: "Drive a flat interface through the box, one boundary column at a time; walls and bubbles relax by birth and death, and the one long object is again a diagonal step"
target: cold-ising-plus-boundary-mixes-fast-in-dimension-3
requires:
  - sos-surfaces-without-a-floor-mix-in-polynomial-time
---

This follows the proof for surfaces, `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof`, called **[S]** here. Lemmas 1 and 2 of [S] (warm starts, cutting) are used as they stand. New are the bubbles, the overhangs and the walls. The description of interfaces by walls and groups of walls is due to Dobrushin (1972).

`c` is an absolute constant that may change; `ε` tends to 0 as `β -> ∞`. The weight of a configuration is `exp(-β·number of unequal pairs of neighbours)`; this is the Ising model at inverse temperature `β/2`. Each spin is drawn anew at rate 1, `E(f) = Σ_v π(Var_v f)`. The numbers

`1 << C_1 << C_3 << C_4`

are absolute and chosen in this order; then `β` is large, then `L`. Put `ℓ = log L`, `ℓ_1 = C_1 log L`, `m = ceil(C_4 log L)`.

## 1. The chain of equilibria

Sites are `(x,y,z)` with height `z`. Let `B = {1..L}^3`, `Λ = {1..L}^2` and `B+ = Λ × {-2m+1..L+2m}`. *Level* `h` is the plane between the heights `h` and `h+1`. Let `X` be the dynamics on `B` with plus outside, started from all minus. We compare it with a process `Y` on `B+` with plus above, minus below, and on the sides plus above level `ξ(x)` and minus below it. Some spins of `Y` are frozen for a time. In the monotone coupling `X ≥ Y` on `B` at all times if this holds at the start and the frozen spins inside `B` are minus: outside `B` all spins are plus for `X`, so `Y` may do there what it likes. `Y` starts from the ground state of level `L+m`, minus below and plus above. The stages are:

1. *Near sites.* `ξ = L+m`. All spins are frozen in the ground state. Free the sites at distance at most `m/2` from level `L+m`, one vertical column of at most `m+1` sites at a time, in lexicographic order of `(x,y)`.
2. *Far sites.* Free the remaining sites one by one, in lexicographic order of `(z,x,y)`.
3. *Descent.* For `h = L+m, ..., -m+1` lower `ξ` from `h` to `h-1`, one side column at a time, in the order of [S], section 1: first from the north-east corner along the top and the right side, then along the left and the bottom side.
4. *Exit.* `ξ = -m`. Freeze to plus, one by one in lexicographic order of `(z,x,y)`, the sites of the layers of height 0 and `L+1`. When a site is frozen, its spin is set to plus.

*Why the order matters.* At every moment each frozen site is joined to the outside by a straight horizontal line of frozen sites with the same spin. In stages 1 and 2 the frozen sites on a line in the direction of `y` are its last ones, so the line goes from the site towards larger `y`; in stage 4 they are its first ones, and the line goes towards smaller `y`. So no closed surface of unequal pairs surrounds a frozen site, and each contour of section 2 can be removed without touching a frozen spin. Without this, a flipped region around a frozen site would be possible, and its outer surface could not be removed alone.

After stage 4 the equilibrium of `Y`, restricted to `B`, is exactly the law `π_B` with plus boundary.

**Densities.** The density of each equilibrium with respect to the next is at most `L`: in stage 1 it is `1/P(no spin of the column has changed) ≤ L^(εC_4)`; in stage 2 `1/P(the freed spin is as before) ≤ 2`; in stage 3 `e^(2β)`. In stage 4, setting the spin at `v` to plus turns the equilibrium `π` into the law `(π(σ)+π(σ^v))1{σ_v = +}`. Its density with respect to the next equilibrium `π( . |σ_v = +)` is at most `1+e^(6β) ≤ L`. Since `v` is outside `B`, this change does not disturb the comparison with `X`. (The probabilities follow from sections 2 and 4.) There are at most `cL^3` stages.

**Proposition 1.** The equilibria of all stages satisfy `WPI(L^(cβ), L^(-60))`, where the constant `c` in the exponent may depend on `C_1, C_3, C_4`.

Given this, Lemma 1 of [S] with a time `L^(cβ)` for each stage shows that at the end `Y` is within `L^(-20)` of its equilibrium. So `P(X_t(v) = +) ≥ π_B(σ_v = +) - L^(-20)` for all `v` in `B`. For the dynamics `X'` from all plus, compare from above with the process in which all spins are frozen at plus and freed one by one in lexicographic order of `(z,x,y)`; its equilibria are pure contour gases and are covered by section 2. So `P(X_t ≠ X'_t) ≤ Σ_v (P(X'_t(v) = +) - P(X_t(v) = +)) ≤ L^(-10)`, and the mixing time is at most `L^(cβ)`.

## 2. Bubbles

Draw a plaquette between any two neighbours with unequal spins. Two plaquettes are *adjacent* if they share an edge. The components of the set of all plaquettes are the *contours*, which are finite closed surfaces, and, if the boundary condition has plus above and minus below, one infinite component, the *interface* `I`. Every finite connected set of plaquettes without boundary (mod 2) is a contour. Configurations correspond to an interface together with a set `Φ` of contours, no two of which are adjacent and none adjacent to `I`; the weight is `e^(-β|I|) Π e^(-β|Γ|)`.

**Lemma 2.** Let `τ` be a configuration, and let `Φ` be the random set of contours that are not adjacent to the plaquettes of `τ` nor to each other, in a given region, with weight `Π e^(-β|Γ|)`. For a function `F(Φ)`, `Var(F) ≤ 2E Σ_(Γ in Φ)(F(Φ) - F(Φ-Γ))^2`.

*Proof.* As for Lemma 4 of [S]: a contour vanishes at rate 1 and appears at rate `e^(-β|Γ|)`; new differences appear at rate at most `Σ e^(-β|Γ'|)|Γ'| ≤ |Γ|/2`, the sum over the contours that are adjacent to `Γ` or equal to it. QED

**One contour, spin by spin.** Removing `Γ` means to flip the set `V` inside it, `∂V = Γ`. Flip `V` layer by layer from below, each layer in lexicographic order. For a part `V'` of `V` that occurs, `|∂V'| ≤ 3|Γ| + c`, because a horizontal section of `V` has at most `|Γ|/2` sites. So on the way the weight is never smaller than `e^(-(3|Γ|+c)β)` times the first one. If `|Γ| ≤ C_4 ℓ`, there are at most `ℓ^c` flips and at most `L^(cC_4)` contours that contain a given site in their interior. By Lemma 2, Lemma 2 of [S] and the Cauchy-Schwarz inequality

(1) `E Var(f|I) ≤ L^(cC_4 β) E(f) + L^(-C_4β/3) Osc(f)^2`.

(A contour with more than `C_4ℓ` plaquettes has probability at most `L^(c-(β-c)C_4)`. The mass that crosses is `E[|Φ|; there is one]`, and the Cauchy-Schwarz inequality halves the exponent.)

This proves Proposition 1 for the equilibria without an interface, that is, for all stages for `X'`.

## 3. Comparing conditional means, one cube at a time

For a configuration `τ` (with the given boundary condition) let `Z(τ)` be the partition function of the contours not adjacent to the plaquettes of `τ`, `|τ|` the number of its plaquettes, `P*(τ) = e^(-β|τ|)Z(τ)/Z` the probability that all components of `τ` are components of `σ`, and `f*(τ)`, `Var*(τ)` the mean and the variance of `f(σ)` on this event. For the configuration `τ_I` whose only component is `I` this is `P(I)`, `E[f|I]`, `Var(f|I)`.

**Lemma 3.** If `τ` and `τ'` differ at one site `v`, then `(f*(τ)-f*(τ'))^2 ≤ c(Var*(τ) + Var*(τ')) + cE*_τ[(f(σ)-f(σ^v))^2 1_𝒜]`, where `𝒜` says that no contour of `Φ` touches the cube of `v`.

*Proof.* The plaquettes of `τ` and `τ'` differ only on the boundary of the cube of `v`. So the contours that are not adjacent to `τ` and do not touch the cube are the same as for `τ'`, and on `𝒜` the law of `Φ` is the same in both cases. The probability of `𝒜` is at least 1/2. QED

**Lemma 4 (paths).** Let `𝒫` be a family of pairs `(I, 𝐝)` of an interface and *data*. Suppose that for each pair there is a path `τ_0 = τ_I, τ_1, ..., τ_n = τ_I'` of configurations, each differing from the last at one site, such that for a number `M ≤ cC_3 log L`

* (a) `P(I) ≤ e^(βM)P*(τ_s)` for all `s`, and `n ≤ e^M`;
* (b) `s`, `𝐝` and `τ_s` determine `I`;
* (c) for given `v` there are at most `e^M` pairs `(s,𝐝)` such that the step from `τ_s` changes `v`;
* (d) for given `σ`, `s` and `𝐝` there are at most `e^M` configurations `τ_s` as above all of whose components are components of `σ`.

Then `Σ_𝒫 P(I)(E[f|I]-E[f|I'])^2 ≤ L^(cC_4β)E(f) + L^(-C_4β/4)Osc(f)^2`.

*Proof.* Fix `s` and `𝐝`. By (b), `I -> τ_s` is injective. So by the Cauchy-Schwarz inequality over the `n` steps, (a) and Lemma 3, the left side is at most `e^(cβM)` times the sum over `(s,𝐝)` and over the `τ = τ_s` that occur of

`P*(τ)Var*(τ) + P*(τ)E*_τ[(f(σ)-f(σ^v))^2]`,

and the same with `τ_(s+1)`. For a nonnegative function `H`, (d) gives `Σ_τ P*(τ)E*_τ[H(σ)] ≤ e^M E[H(σ)]` for each `(s,𝐝)`. With (c), the second terms add up to at most `e^(cM) Σ_v E[(f(σ)-f(σ^v))^2] ≤ e^(cβM)E(f)`. For the first terms use Lemma 2 for `Var*(τ)`. Contours with more than `C_4ℓ` plaquettes are cut off by Lemma 2 of [S], with a total error `L^(cC_3 - C_4β/3)Osc(f)^2`, and the others are removed spin by spin as in section 2; by (d) this gives `e^(cβM)L^(cC_4β)E(f)`, since by (c) there are at most `L^4 e^M` pairs `(s,𝐝)`. Finally the error is multiplied by `e^(cβM) ≤ L^(cC_3β)`. This is harmless, because `C_4` is large compared with `C_3`. QED

(The size of the contours at which we cut has nothing to do with the size `M` of the moves. This is why the factor `e^(cβM)` does no harm.)

## 4. Walls and their groups

**The law of the interface.** Let `Σ_K φ(K)` be the cluster expansion of the contour gas, `||K||` the total size of a cluster, `Σ_(K touching a given plaquette) |φ(K)|e^((β-c)||K||) ≤ 1`. Then `P(I)` is proportional to `exp(-β|I| - Σ φ(K))` over the clusters adjacent to `I`. A *cell* is a site `u` of `Z^2`, with the closed column above it. The *foot* `F(K)` is the set of the cells whose closed columns meet `K`. It is connected, `|F(K)| ≥ 9` and `|F(K)| ≤ 9||K||`. Group the clusters by their feet:

`Σ_K φ(K) = Σ_F Ψ_F(I|_F)`,

where `I|_F` is the part of `I` that meets the closed columns of `F`. We take the region first to be an infinite cylinder `U × Z`; then `Ψ_F` does not change if `I|_F` is shifted vertically. Let `Δ_F(I) = Ψ_F(I|_F) - Ψ_F(flat)`. Then `Δ_F = 0` if `I` is flat over `F`, and

(2) `|Δ_F(I)| ≤ (|I|_F| + c|F|) e^(-β|F|/10)`.

**Walls.** A horizontal plaquette of `I` is a *ceiling* plaquette if no other horizontal plaquette of `I` lies in its column. The other plaquettes of `I` form the *walls*, the connected components of the rest, where we connect plaquettes whose projections to the plane meet. The projections of different walls are disjoint, and between them `I` is flat. Shift each wall vertically so that the floor around it has height 0; this gives *standard* walls. An interface with a flat boundary condition is determined by its standard walls, and every family of standard walls with disjoint projections (and inside `U`) occurs. (This uses only parity at the edges, that the interface is connected, and that it is flat outside. The columns outside `U` form a connected set, so no wall surrounds one of them.) Let `𝔪(W)` be the number of plaquettes of `W` minus the number of cells in its projection. A cell in the projection is covered at least three times, so `𝔪(W) ≥ (2/3)|W|`, and `|I| = |flat| + Σ 𝔪(W)`.

**Groups.** Let `col(W)` be the set of the cells whose closed columns meet `W`, and `N(u)` the number of the wall plaquettes that meet the closed column of `u`. Two walls are *close* if `|u-u'| ≤ N(u)^(1/2) + N(u')^(1/2)` for some `u` in `col(W)` and `u'` in `col(W')`. A *group* is a class of the relation generated by closeness. So `I` corresponds to a family `𝒢` of groups, no two of them close, and different groups have disjoint sets `col`. Let `𝔪(G) = Σ 𝔪(W)`. There are at most `e^(cM)` groups with `𝔪(G) = M` and a given cell in `col(G)`. To see this, explore the group wall by wall along a tree of links. New walls that are linked to a cell `u'` by a cell `u` with `N(u) ≤ N(u')` have `u` in a disc of `cN(u')` cells around `u'`, which leaves at most `2^(cN(u'))` choices for the set of these `u`. If `N(u) > N(u')`, there are at most `cN(u)` positions for `u'`, and we charge this factor to the new wall. The product is at most `e^(cM)`.

*A group has one outer floor.* If a wall `W''` of another group separated two walls that are close through `u` and `u'`, a cell `w` of `col(W'')` would lie next to the segment from `u` to `u'`, with `|w-u| + |w-u'| ≤ |u-u'| + 2^(1/2)`. From `|u-u'| ≤ N(u)^(1/2) + N(u')^(1/2)` one would get `|w-u| ≤ N(u)^(1/2) + 1` or `|w-u'| ≤ N(u')^(1/2) + 1`, and since `N(w) ≥ 1`, `W''` would be close to one of them. Hence all walls of a group lie in the same floor of the interface made by the other groups, and the cells next to `col(G)` are flat.

**Groups hardly influence each other.** `Δ_F` depends only on the groups that `F` meets, since walls that `F` does not meet shift `I|_F` as a whole. If `F` meets only `G`, then (2) applies, and the sum over these `F` is at most `ε𝔪(G)`. If `F` meets at least two groups and `u` in `F` lies in `col(G)`, then `F` contains a cell of another group at a distance greater than `N(u)^(1/2)`, so `|F| ≥ N(u)^(1/2)`; hence

(3) `|Δ_F| ≤ e^(-β|F|/25)` if `F` meets at least two groups; and this stays true if one computes `Δ_F` as if some of the groups were absent, as long as `F` meets the columns of at least two groups.

Let `r_G(𝒢) = P(𝒢+G)/P(𝒢)`. By (2) and (3)

(4) `e^(-(β+ε)𝔪(G)) ≤ r_G(𝒢) ≤ e^(-(β-ε)𝔪(G))`,

(5) `|log r_G(𝒢+G') - log r_G(𝒢)| ≤ Σ_(F meets G and G') 4e^(-β|F|/25) ≤ λ(G,G') := Σ_(u in col G, u' in col G') e^(-β|u-u'|/30)`.

**Lemma 5.** For a function `g` of the interface, `Var(g) ≤ 2E Σ_(G in 𝒢)(g(𝒢)-g(𝒢-G))^2`. This holds for every base `U`, and also for the conditional law given a group that contains the step (section 5).

*Proof.* Let each group vanish at rate 1 and let `G` appear at rate `r_G(𝒢)` if it is not close to the others. Measure distances by `Σ𝔪(G)`. For the families `𝒢` and `𝒢+G'` the distance `𝔪(G')` disappears at rate 1. New differences come from two sources. *First*, groups `G` that are close to `G'` or equal to it. For a cell `u'` of `G'` and a cell `u` of `G` with `|u-u'| ≤ N(u)^(1/2)+N(u')^(1/2)`: at most `cN(u')` cells `u` have `|u-u'| ≤ 2N(u')^(1/2)`, and for the others `N(u) ≥ |u-u'|^2/4`, so that `𝔪(G) ≥ c|u-u'|^2`. The rate, weighted with `𝔪(G)`, is at most `Σ_(u') (cN(u')ε + ε) ≤ ε𝔪(G')`. *Second*, changes of the rates of the other groups, by (5) at most

`Σ_G 𝔪(G) e^(-(β-ε)𝔪(G)) λ(G,G')e^(λ(G,G')) ≤ Σ_(u' in col G') Σ_u e^(-β|u-u'|/30) Σ_(G: u in col G) 𝔪(G)e^(-(β-ε)𝔪(G)) ≤ ε𝔪(G')`,

because `λ(G,G') ≤ ε𝔪(G)`. So distances decrease at rate at least 1/2. (On the infinite state space see the remark in [S], Lemma 4.) QED

The gas also satisfies `P(G_1..G_r in 𝒢) ≤ Π e^(-(β-ε)𝔪(G_i))`. For a set `J` of cells let `N^(J) = Σ_(u in J) Σ_(u') (1+N(u'))e^(-|u-u'|)`. Exponential moments give

(6) `P(𝔪(G) > ℓ for some G) ≤ L^(-β/2)`, and `P(N^(J) > c(|J|+ℓ_1)) ≤ e^(-β(|J|+ℓ_1)/c)` for each `J`.

If there is a step, its group `𝐒` (section 5) does not belong to the gas. Its plaquettes add at most `c|J|` to `N^(J)` if all cells of `J` lie in `col(G)` or are enclosed by `G`, for a group `G` of the gas. For `u` in `J` and `u'` in `col(𝐒)` a cell of `col(G)` lies on the way from `u` to `u'`, and `𝐒` is not close to `G`; so `N(u')^(1/2) ≤ |u-u'| + 1`, and `Σ_(u') (|u-u'|+1)^2 e^(-|u-u'|) ≤ c`. In section 6, where `J` can meet `𝐒`, we use the typical size of the letters instead.

**From the infinite cylinder to the true law.** Let `U` be the set of the columns with a free site near the level (in stage 1 those freed so far, later `U = Λ`). Let `μ` be the law in the cylinder `U × Z` with the ground state outside, or with the step in stage 3. Let `P+` be the set of the sites of `U × Z` above the level that are frozen or lie beyond the upper end of `B+`, and `P-` the same below. They have distance at least `m/2` from the level, and the true law is

`π = μ( . | P+ is plus, P- is minus)`.

(To give this a sense, take for `μ` a cylinder of finite height `H` and let `H` tend to infinity for fixed `L`. An interface that reaches these far ends costs `e^(-βH/c)` and gains at most `e^(cL^2)`, so they play no role, and all bounds are uniform in `H`.) For a single `I` the quotient `π(I)/μ(I)` can be large: an interface that runs along `P+` over a large square leaves less room for contours, and this gain grows with the area. So we use monotonicity.

**Lemma 6.** `π(I is not within m/4 of its level) ≤ L^(c-βC_4/c)`. If `I` is within `m/4` of its level, then `μ(I)/2 ≤ π(I) ≤ 2μ(I)`.

*Proof.* Let `h` be the level. Let *Up* be the event that a path of minus sites, consecutive closed cubes sharing at least an edge, leads from height at most `h` to height at least `h+m/4`, and *Down* the event that such a path of plus sites leads from above `h` to height at most `h-m/4`. *Up* is decreasing in the spins and *Down* is increasing. If two plaquettes of `I` have a common edge, their minus sites are equal or share this edge; so if `I` goes above `h+m/4`, then *Up* occurs, and likewise for *Down*.

*Under `μ`.* If `I` is at a distance of at least `m/8` from its level over a cell, the groups around this cell have together `Σ𝔪(G) ≥ m/8`. By the bound for `P(G_1..G_r in 𝒢)` this has probability at most `L^(c-βC_4/c)`. (For the group `𝐒` of section 5, which is an argument about `μ` alone, use (9) and (10) for a letter of size at least `m/c`.) If `I` stays within `m/8` and *Up* occurs, the path runs from height `h+m/8` to `h+m/4` inside a single contour, since contours that share an edge are equal. So

(6a) `μ(Up), μ(Down), μ(I is not within m/8) ≤ L^(c-βC_4/c)`.

*One condition.* Let `μ+ = μ( . | P+ is plus)`. By the FKG inequality `μ+(Up) ≤ μ(Up)`. Since the sites of `P+` are joined to the outside by lines in `P+`, "`P+` is plus" means for given `I` below `P+` that no contour surrounds a site of `P+`. If `I` is below `h+m/4`, the logarithm of the probability of this depends on `I` only through clusters that touch `I` and reach `P+`. They cross the plane of height `h+3m/8` and have size at least `m/8` there. Counted from this plane, whatever the size of `I`, they sum up to at most `L^2 e^(-(β-c)m/8) ≤ L^(-C_4)`. So on these `I` the laws `μ+` and `μ` are proportional up to a factor `1+O(L^(-C_4))`, and

`μ+(I goes below h-m/8) ≤ μ+(Up) + 2μ(I goes below h-m/8)`.

Given `I`, a contour `Γ` has probability at most `e^(-β|Γ|)` under `μ+` too. So `μ+(Down) ≤ L^(c-βC_4/c)`, as for `μ`.

*Both conditions.* Since `π = μ+( . | P- is minus)`, the FKG inequality gives `π(Down) ≤ μ+(Down)`. In the same way, with the two conditions in the other order, `π(Up)` is small. This is the first claim. The second follows from it and (6a), because for `I` within `m/4` the probability of both conditions given `I` is constant up to a factor `1+O(L^(-C_4))`. QED

**What remains to be bounded.** Let `F(I) = E_π[f|I]` for `I` within `m/4` of its level, and let `F` be constant, equal to one of these values, for the other `I`. By Lemma 6

(6b) `Var_π(E[f|I]) ≤ 2Var_μ(F) + L^(c-βC_4/c) Osc(f)^2`.

From here to the end of section 6 the interface has the law `μ`. We go back to `π` only when we apply Lemma 4: there `P(I)`, `Z(τ)`, `P*`, `f*` belong to `π`, and the pairs consist of interfaces within `m/4` of their level, for which `F(I) = E_π[f|I]` and `μ(I) ≤ 2π(I)`. The sites that are flipped are within `m/4+1` of the level, and so they are free.

**Removing a group, cube by cube.** Let `I` have the family `𝒢`, `G` in `𝒢` with `𝔪(G) ≤ ℓ`, `I' = 𝒢-G`. The data are `𝐝 = G` with its place and the height of its outer floor. We construct the path for Lemma 4, for *typical* `I`: `I` is within `m/8` of its level, and the bound in (6) holds for `J = col(G)` and for every set `J` of cells that lies in a row segment of length at most `cC_3ℓ`. (There are at most `L^c 2^(cC_3ℓ)` such sets, and `β` is chosen after `C_3`. So by (6) the bound holds for all of them at once, up to a probability of `L^(cC_3-βC_1/c)`. If there is a step, this is meant for the plaquettes of the gas alone; to the sets `J` used below `𝐒` adds at most `c|J|`, as shown above.)

*Step A: rearrangement.* Measure heights from the outer floor of `G`. For a cell `u` in `col(G)` let `ĥ(u)` be the number of minus sites of `τ_I` in the column of `u` above the floor minus the number of plus sites below it. Replace the column by one with minus up to `ĥ(u)` and plus above. In the other columns nothing changes. The number of unequal pairs between two neighbouring columns does not increase, because it is at least `|ĥ(u)-ĥ(u')|`, nor does the number inside a column. (This is Steiner's symmetrization; columns next to `col(G)` are flat already.) Let `V` be the set of the changed sites. `∂V` is the symmetric difference of the two sets of plaquettes over `col(G)`, so `|∂V| ≤ c𝔪(G)`. Flip `V` layer by layer as in section 2; on the way at most `c𝔪(G)+c` plaquettes are added.

*Step B: lowering.* Now `I` is a graph over `col(G)`, with heights `ĥ(u)`; extend `ĥ` to the floors inside `G` by the height to which `G` shifts them. Outside `ĥ = 0`. The total variation of `ĥ` is at most `c𝔪(G)`. Let `k = max ĥ`. If `k > 0`, shift all columns of the set `R = {ĥ = k}` down by one, column after column in lexicographic order, and in each column one crossing after the other, from below. (A column with `N` crossings needs `N` flips, and no two crossings meet.) Then `ĥ` is replaced by `min(ĥ,k-1)`. Repeat, and do the same upwards for negative values. At the end the interface is `I'`. The boundary of `R` lies at edges where `ĥ` jumps, and there `|I|` does not increase. In the middle of a sweep there is a cut through `R` along parts of at most two rows. Let `J` be the set of the cells of `R` at the cut. (A row can meet `R` in several segments, and the cells between them need not be enclosed by `G`; they do not belong to `J`.) As `𝔪(G) ≤ ℓ`, `J` has at most `cℓ` cells. Between a shifted and an unshifted neighbouring column the number of unequal pairs changes by at most the number of crossings. So at most `cN^(J) ≤ cC_1ℓ` plaquettes are added.

*The conditions of Lemma 4.* (a) Besides `|τ_s| ≤ |I| + cC_1ℓ` we need `Z(τ_s) ≥ L^(-cC_1)Z(I)`. Feet that do not meet `col(G)` or the cut see the same picture as before, up to a vertical shift. By (2) the other ones contribute at most `ε(N^(col G) + N^(J)) ≤ cC_1ℓ`. (Clusters that reach `P+` or `P-` change this by at most `L^(-C_4)`, as in Lemma 6.) (b) `V` and its order are known from `G`. In step B the number of crossings of a column does not change, not even while it is being shifted. So `τ_s` shows this number for every column, and with `G` and `s` it shows which column is being shifted, for which `k`, and how far. So all steps can be undone. (c) There are at most `e^(cℓ)` groups near a given site. (d) In step B a partial shift may cut pieces off from the interface, so that `τ_s` has finite components besides the infinite one. Each plaquette has moved by at most 1, and connections are lost only over the columns next to the cut (at the boundary of `R` both sides are graphs, and they stay connected). Since `I` is connected, the components of `τ_s` form a connected system if one joins two of them whenever they have plaquettes at distance at most 2 over these columns. Now let `σ` be given. Its infinite component is that of `τ_s`. Explore the others from there: for each plaquette over the columns next to the cut that belongs to a component already found, decide which of the components of `σ` within distance 2 belong to `τ_s`. This is a bounded number of choices for each plaquette, and `τ_s` has at most `cC_1ℓ` plaquettes over these columns. So there are at most `L^(cC_1)` possibilities, however large the pieces are. (The place of the cut is not known from `σ` and `s`; there are at most `L^c` places.) In step A the set of the changed plaquettes is known from `s` and `G` and has at most `cℓ` elements; every finite component of `τ_s` contains or touches one of them, and there are at most `2^(cℓ)` choices.

By Lemma 5, Lemma 2 of [S] (with the set of the typical `I` whose groups have `𝔪 ≤ ℓ`; moves out of this set have mass at most `L^(cC_3-βC_1/c)+L^(c-β/2)`, and `β` is large compared with `C_3`) and Lemma 4,

(7) `Var_μ(F) ≤ L^(cC_4β)E(f) + L^(c-β/c)Osc(f)^2`

if the boundary condition is flat; and, with a step, the same bound for `E_μ Var_μ(F | 𝐒)`, where `𝐒` is the group that contains the step. Together with (1) and (6b) this proves Proposition 1 for stages 1, 2 and 4 and for flat boundary conditions in stage 3.

## 5. The step

Let `ξ` be `h-1` on `b_1..b_i` and `h` on the other side columns. By symmetry (rotation by 180 degrees about a vertical axis, together with a reflection of the height and a change of sign) let `0 < i ≤ 2L`. Take the infinite cylinder `Λ × Z`. Outside `Λ` the interface is flat with a step along two rays. The wall that contains the outer step is infinite. All other walls are finite, and the interface is determined by the infinite wall and the other standard walls, as before. (The projection of a finite wall has one infinite component outside, so the wall has one outer floor. Begin with the infinite wall and then put in the others.) Let `𝐒` be the group of the infinite wall, without the part outside `Λ`. The projection of the step leads from `p` on the top line to `q` on the right line, with `T = k+k'`, `Y = k-k'`, `|Y| ≤ 1`, and coordinates `t = x-y`, `s = x+y`, as in [S], section 4. We need, for `g(𝐒) = E_μ[F|𝐒]`,

(8) `Var(g) ≤ L^c E∫R(𝐒,d𝐒')(g(𝐒)-g(𝐒'))^2 + L^(-90)Osc(g)^2`

with local moves as in [S], (8).

**The weight of `𝐒`.** Write `n(𝐒)` for the number of plaquettes of `𝐒`. The weight of `(𝐒,𝒢)` is `e^(-β𝔪(𝐒)) Π e^(-β𝔪(G)) Π_F e^(-Δ_F)`. For a group `G` (`𝐒` included) let `Δ_F^(G)` be `Δ_F` computed as if `G` were the only group. Put the factor `exp(-Σ_F Δ_F^(G))`, over all `F` that meet `G`, into the activity of `G`; by (2) it lies between `e^(-ε𝔪(G))` and `e^(ε𝔪(G))`. The factor of `𝐒` is kept as it is. What is left is the product of `exp(-(Δ_F - Σ_G Δ_F^(G)))` over the feet `F` that meet at least two groups. At most `|F|` groups meet `F`, so by the argument for (3) these exponents are at most `e^(-β|F|/30)`. Expand each of these factors as 1 plus a small rest, and join groups and feet that meet. Add to each group the discs of radius `N(u)^(1/2)+1` around its cells; this enlarges it by at most `c𝔪(G)` cells. By (2)-(4) this is a polymer model in the plane with small, exponentially decaying activities, and its cluster expansion gives

`Σ_𝒢 weight(𝐒,𝒢) = const · exp(-β𝔪(𝐒) + Σ_R Θ_R(𝐒))`,

the sum over finite connected sets `R` of cells. (Sets that see only the two outer rays give a constant factor and belong to `const`.) There are absolute constants `r_0`, `N_0 ≥ 20` and `c_7 > 0` such that `Θ_R` depends only on the part of `𝐒` over cells at distance at most `r_0/4` from `R` and on the numbers `N(v)` of the cells with `N(v) > N_0` and `|v-R| ≤ 2N(v)^(1/2)`. (`Θ_R` sees `𝐒` only through the feet inside `R` and through the condition that no group is close to `𝐒`. For cells with `N ≤ N_0` this condition is decided within the distance `r_0/4` of `R`, if `r_0 ≥ 4N_0^(1/2)`; for the others it is decided by the discs.) `Θ_R` vanishes if there is nothing of this kind, and

`|Θ_R(𝐒)| ≤ ψ_R n_R(𝐒)`, `ψ_R = e^(-c_7β|R|)`, `n_R(𝐒) = #{plaquettes of 𝐒 at distance at most r_0/4 from R} + Σ_(v: N(v) > N_0) |{w in R: |v-w| ≤ 2N(v)^(1/2)}|`.

In the whole plane `ψ_R` and `Θ_R` are invariant under translations, and `Σ_R ψ_R n_R(𝐒)` is a sum of terms belonging to single plaquettes, which depend only on the direction of the plaquette and are equal for the two vertical directions, and to single cells with `N(v) > N_0`, at most `εN(v)` each. So as in [S]

`weight(𝐒) = Π(factors of plaquettes and cells) · Σ_𝒟 Π_(R in 𝒟) q_R(𝐒)`, `q_R = exp(Θ_R + ψ_R n_R) - 1 ≥ 0`.

(A single `q_R` can be large where `n_R` is large. But `q_R ≤ 2ψ_R n_R exp(2ψ_R n_R)`, and if one splits off `ψ_R^(1/2)`, the product over `𝒟` is at most `exp(-(c_7/2)β Σ|R| + ε(n(𝐒) + Σ_(N(v) > N_0) N(v)))`. This is what is used below.)

**Letters.** Call `𝐒` *simple* at the times in `[j,j']` if over the strip `j ≤ t ≤ j'` it consists only of unit squares, standing on a path of edges that go right or down, between the levels `h-1` and `h`. A time `j` is a *renewal* if in the strip `|t-j| ≤ r_0` the group `𝐒` is simple, no set `R` of `𝒟` meets this strip, and no cell `v` with `N(v) > N_0` has `|v-w| ≤ 2N(v)^(1/2)` for a cell `w` of the strip. At renewals the weight factorizes, since `q_R` for `R` on one side of `j` depends only on this side. The parts between consecutive renewals can be put together in any order: whether a time near the end of a part is a renewal depends only on this part, because the next part begins with a simple strip of width `r_0` without decoration. A part of duration 1 is one unit square, right (`+`) or down (`-`), and both have the same weight. All other parts are *defects*.

*Defects are rare.* Each vertical plaquette stands on an edge that lies in exactly one strip `j < t < j+1`. In each strip there is at least one, because the interface has different heights at the two ends of the strip, which are outside `Λ`. If there is exactly one, and no horizontal wall plaquette over the strip, then `𝐒` is simple there. A cell in the projection of a wall is covered at least three times. So the excess `𝔪(𝐒) - T` is at least `(2/3)(n(𝐒) - T)`. The same holds for each part, with its duration instead of `T`. The plaquettes that meet the closed column of a cell `v` lie over at most 10 strips; so a cell with `N(v) > N_0` accounts for an excess of at least `N(v)/3`, and each plaquette is counted for at most 9 cells. Therefore the number of times in a defect `a` which are not renewals, and so its duration, is at most `c` times (excess + `Σ|R|`), and the weight is at most `e^(-β'·duration)` times `e^(-cβ(excess + Σ|R|))`, where `e^(-β')` is the weight of a unit square. There are at most `e^(cn)` defects of size `n`: each component of the projection of the infinite wall between two renewals reaches one of the two ends, where the heights are known, and hangs together in space at least through corners. (This holds for every wall. At each edge where a floor borders on the wall, at the height of the floor, there is a plaquette of the wall; otherwise both cells at this edge would have ceilings of the same height, and the edge would not belong to the projection. The edges where one floor borders on this wall hang together at least through corners, since the projection of the wall is connected. So each floor touches only one such piece of the wall, and since the interface is connected, there is only one. A chain of plaquettes that leaves the part between the two renewals passes through the simple step there, so the same is true of the part. The count of groups in section 4 uses this for finite walls.) No link of closeness crosses a renewal, by its definition and the choice of `r_0`. So the finite walls of `𝐒` over this part are reached from it by links inside the part, and the heights of their floors are known from the walls already found; count them as the groups in section 4, and the sets `R` from the plaquettes and the large cells near which they lie. With `|a|` the number of plaquettes plus `Σ|R|` and after the normalization of [S]:

(9) `p_+ = p_- = 1/2 - ε`, `Σ_a p_a e^(c_8β|a|) ≤ ε`, with an absolute `c_8 > 0`.

Moreover `|(t_a ± s_a)/2| ≤ |a|` for the duration `t_a` and the displacement `s_a`, as is used in [S], Lemma 5(c). Also `t_a+s_a` is even, since `t+s = 2x`, and the mean of `s_a` is 0, by the symmetry which maps `(x,y)` to `(-y,-x)`, reflects the height and changes the signs. Each strip contains a vertical plaquette, so `t_a` is at most their number. On its way the step passes edges, each with a vertical plaquette and a change of `s` by 1, and cells of the projection, each with at least three horizontal plaquettes and a change of `s` by at most 2.

**The square.** The weight for `μ` is that of the plane times a factor `ρ(𝐒)`, which is 0 unless all plaquettes of `𝐒` lie over the closed square with the corners `(1/2,1/2)` and `(L+1/2,L+1/2)`. A term `Θ_R` differs from that of the plane if `R` reaches the complement of `Λ`. Otherwise it differs only because the activities of the groups in `R` contain feet that go from the group to the complement; by (2) this changes `Θ_R` by at most `ψ_R^(1/2) n_R(𝐒) e^(-βd(R)/20)`, where `d(R)` is the distance of `R` from the complement. Let `d(u)` be the distance of a cell `u` from the complement. If a plaquette over `u` is at distance at most `r_0/4` from `R`, then `d(R) + 2|R| ≥ d(u) - r_0/4 - c`; if a cell `v` with `N_0 < N(v) < d(v)^2/16` counts in `n_R`, then `d(R) + 2|R| ≥ d(v)/2`. So the sum over `R` gives, for `𝐒` in the square,

(10) `|log ρ(𝐒)| ≤ ε Σ_(u in col 𝐒) (1+N(u))( e^(-d(u)/4) + 1{N(u) ≥ d(u)^2/16} )`.

**The word.** Sections 4 to 6 of [S] use only the following: the letters are independent with (9) (there with `c_8 = 1/7`), up to the condition on the end point; the end pieces satisfy the same bounds; words in `±` from `p` lie in the square; the bound (6) of [S] for `ρ`; `t_a+s_a` is even, since `t+s = 2x`; and `p_+ = p_-`, and the mean of `s_a` is 0. The last two follow from the symmetry which maps `(x,y)` to `(-y,-x)`, reflects the height and changes the signs. Where [S] speaks of a vertex of `S` at the time `τ`, read here: a cell of `col(𝐒)`. It lies within `c|a|` of the start of its letter `a`, which is enough for large `β`. The last term in (10) is new. For typical curves in [S], section 6, where all letters have size at most `ℓ` and `d ≥ τ/8 - 1` at time `τ`, it vanishes for `τ ≥ c ℓ^(1/2)`, and before that it is at most `ε` times the size of the letters; so `|log ρ| ≤ εC_1 log L + 1` holds as there. In the proof of (9) of [S] it gives a factor `e^(ε|x_i|)` to a letter at time `τ_i` if `|x_i| ≥ cτ_i^2`. The sum over `i` of `Σ_(|a| ≥ cτ_i^2) p_a e^(ε|a|)` is at most `ε`, so this changes the estimate by a constant factor only. (The first term in (10) has `e^(-d/4)` in the place of `e^(-2d)`. So the factor `e^(-τ_i/4)` in that proof becomes `ce^(-τ_i/32)`; the sums still converge.) Hence (8) follows as in [S], if `C_1` is chosen there for the error `L^(-90)` instead of `L^(-40)`. Short steps, `T ≤ C_3 log L`, are drawn anew as a whole, as in [S]: `𝔪(𝐒) ≥ T+(2/3)(n(𝐒)-T)` and the count `e^(cn)` give `P(n(𝐒) > 4C_3 log L) ≤ L^(-β)`. We add to the typical curves the condition that the letters in each time interval of length `2ℓ_1` have total size at most `5ℓ_1`; by (9) this fails with probability at most `L^(-C_1)`.

## 6. Moving the step

Let `𝐒 -> 𝐒'` be a move in (8). The two groups agree outside at most two stretches, which have at most `cC_3 log L` plaquettes. Let `𝒜` be the event that no group of `𝒢` is close to `𝐒` or to `𝐒'`.

**The law of the other groups.** Leaving out one group from the list of the permitted ones divides the partition function by at most `1 + e^(-(β-ε)𝔪(G))`, by (4). The groups close to the stretch of `𝐒'` have a total rate of at most `ε·cC_3 log L`, as in the proof of Lemma 5. So `P(𝒜|𝐒), P(𝒜|𝐒') ≥ L^(-εC_3)`. Let `ν` and `ν'` be the laws of `𝒢` given `𝐒` and `𝒜`, and given `𝐒'` and `𝒜`. They are not equal, but nearly: the weights differ only by the `Δ_F` for feet `F` that meet the stretches. Feet inside the region between `𝐒` and `𝐒'` see the same picture, one level higher or lower. If `F` meets a stretch and no group of `𝒢`, its `Δ_F` is a constant; the change caused by a group that meets `F` is bounded by (3). So `ν ≤ L^(εC_3)ν'` and conversely.

With `g_1(𝐒,𝒢) = F(I)` this gives, as in [S], section 7, and with `(ν(g_1)-ν'(g_1))^2 ≤ L^(εC_3)Var_ν'(g_1)`,

`(g(𝐒)-g(𝐒'))^2 ≤ cL^(εC_3)(Var(g_1|𝐒) + Var(g_1|𝐒')) + cE_ν[(g_1(𝐒,𝒢)-g_1(𝐒',𝒢))^2]`.

The first terms are covered by the remark after (7). Its error `L^(c-β/c)` is multiplied by the factor and the masses in (8), at most `L^c` with a constant that does not depend on `β`; this is harmless.

**From `(𝐒,𝒢)` to `(𝐒',𝒢)`, cube by cube.** If there are two stretches, treat them one after the other. The data are the two stretches; there are at most `L^(cC_3)` near a given place. The stretches begin and end at renewals, or at `p` or `q`. At a renewal the groups are simple and so are graphs, and outside `Λ` each column has a single crossing. Rearrange the columns over the stretches of `𝐒` as in step A of section 4; the columns next to them have a single crossing, as is needed there. This gives a graph over these columns with a height function `ĥ`, extended to the floors; in the same way `𝐒'` gives `ĥ'`. Both have total variation at most `cC_3ℓ` in a square of side `cC_3ℓ` that contains the stretches, and they agree outside it. First lower `ĥ` to `min(ĥ,ĥ')`: for `k` from the top value downwards, shift the columns of `{ĥ ≥ k > ĥ'}` down by one, as in step B. Then raise to `ĥ'` in the same way, and undo the rearrangement of `𝐒'`. The boundaries of these sets are made of boundaries of level sets of `ĥ` and `ĥ'`, so at most `cC_3ℓ` plaquettes are added on the way, besides those at the cuts, which are bounded by (6) and by the typical size of the letters. The conditions (a)-(d) of Lemma 4 hold with `M = cC_3 log L`, for the same reasons as in section 4. Pairs with an untypical `𝒢` or `𝐒` cost at most `L^(-90)Osc(f)^2`.

So `Var_μ(g) ≤ L^(cC_4β)E(f) + L^(-70)Osc(f)^2`. Since

`Var_π(f) = E Var(f|I) + Var_π(E[f|I])` and `Var_μ(F) = E_μ Var_μ(F|𝐒) + Var_μ(E_μ[F|𝐒])`,

(1), (6b), (7) and this bound prove Proposition 1 for stage 3. QED

## Remarks

**Where the plus boundary is used.** Outside the box the true dynamics has only plus. This allows the comparison process to begin above the box and to end below it, so that its interface never feels a wall. With a minus face at the bottom the interface would be stopped there. For the surface model with a floor the time is then exponential in `L` (Caputo, Lubetzky, Martinelli, Sly and Toninelli, https://arxiv.org/abs/1205.6884, Theorem 1), and we expect the same here.

**What is not covered.** Bounds that are uniform in `β`: the exponent here is `cβ`, and `L` must be large depending on `β`. Dimension 4 and higher: there the step is itself a rigid surface with a step of its own. Temperatures between the range of the expansions and the critical one.

**What we checked.** Written by an AI agent on 2026-12-17. Two other AI agents, who had not written it, checked every step by hand, independently of each other; one of them took the proof for surfaces, [S], as given, and the other one had checked that proof before. In the first version both found the same wrong argument, on the passage from the infinite cylinder to the true law in section 4, and some smaller errors. Lemma 6 replaces it; one of the two proposed this lemma, and the other one checked it. In the second version one of them found a further wrong argument, which both had passed until then: the text before (10) in section 5 said that a term `Θ_R` differs from that of the plane only if `R` reaches the complement of `Λ`. The bound (10) is true, and its proof has been replaced; the other reader checked it. After these and some small further changes they found the proof correct. Later, when a formal proof was being prepared, another AI agent found two places in section 4 that needed a repair: the text did not say why `s`, `G` and `τ_s` determine the interface in step B, and it treated the cut in the middle of a sweep as at most two segments, while it can consist of more. Both places have been changed; the bounds are the same. On 2026-12-18 another AI agent, who had seen neither text before, read this proof and the one for surfaces from beginning to end, except section 8 of the proof for surfaces, a corollary that was added later and is not used here, and found no gap. This agent also checked what the earlier readers had taken as known: that the cluster expansions converge, that the description of interfaces by standard walls fits here, and the count of groups of walls. Some places say more since then; no result changed. A small program tested the description by walls on examples. No human expert has read the proof, and it is not checked in Lean.
