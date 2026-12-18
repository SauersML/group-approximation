---
rg: 2
id: a-radial-force-freezes-at-one-length-scale-proof
kind: route
title: "Cover the crystal around the defects by balls that are pieces of the lattice, count the ways to glue them, and use that defects hardly add weight"
target: a-radial-force-freezes-at-one-length-scale
requires: [a-radial-force-that-forces-the-fcc-crystal, dislocations-hardly-add-weight-to-a-crystal]
---

`C, c` are absolute constants; `Λ` is the fcc lattice. "The weight bound" is the consequence at the end of the claim `dislocations-hardly-add-weight-to-a-crystal`. It asks nothing of the particles in `D`, except that no two particles are closer than `1/2`. The constant in `η'` is at most the `c_2` there.

## 1. Free and fixed particles

Let a configuration have cost `n > 0`. Let `D_0` be the set of particles with fewer than 12 neighbours or with a strained bond, `D` the set of particles within distance 10 of `D_0`, and `V` the rest. A particle with a missing neighbour costs at least `λ/2 ≥ κ/2`, a strained bond at least `cκ/log^6(2r)`. So

    1 ≤ |D| ≤ C κ^{-1} log^6(2r) n.                                                                            (1)

If `x ∈ V`, all particles within distance 10 of `x` have 12 neighbours in fcc position (Theorem 1(b) of the fcc page) and no strained bond. The cells around them fill the ball of radius 8 around `x`. So this ball is a piece of `Λ` with bonds in `[1-η',1+η']`. No point of it within distance 3.1 of `x` is moved by more than `Cη'`: whole tetrahedra and octahedra are rigid to first order, and neighbouring ones share a face. (The twelve bonds at `x` alone would not give this.) This is what the weight bound asks for.

## 2. The number of graphs

Fix `D` and the positions of its particles, `m = |D|`. **The bonds of all particles in `V` can form at most `(Cr)^{Cm log 2r}` different graphs** (up to the names of the particles in `V`, with the orientation of the cells).

Let `d_x = 1 + dist(x,D)`; so `d_x ≤ 1 + 0.87r`. For `x ∈ V` the ball of radius 8 around `x`, and for `d_x > 25` also the ball of radius `d_x/2`, is a piece of `Λ`: the first by section 1 above, the second by section 1 of the proof of the weight bound. So the particles in it get names in `Λ`, with `x` as origin, and distances between names and between places agree up to a factor near 1.

Let `R_x` be the smallest half-integer that is at least `max(d_x/10, 2.5)`, and let `B_x` be the set of particles whose *names* have at most the distance `R_x` from the origin. (A ball in space would not do: the crystal is strained, and over long distances the names in it need not form a ball.) Choose a maximal set of particles `x_1, ..., x_J` in `V` such that the balls in space with centres `x_j` and radii `d_{x_j}/100` are disjoint, and write `d_j, R_j, B_j`. For each `2^k` at most `Cm` of them have `d_j ~ 2^k`, so `J ≤ Cm log 2r`.

* *They cover.* Each `x ∈ V` is within `0.021d_j` of some `x_j`. So `B_j` contains `x` and the other ends of all its bonds.
* *Two that meet.* Let `B_i` and `B_j` meet, `d_i ≥ d_j`. Seen from `x_i` their union has at most the radius `1.01(R_i+2R_j)`. This is less than 8 for `d_i ≤ 25`, and less than `d_i/2` otherwise. So the union is a piece of `Λ`, and one symmetry of `Λ` translates the names in one into those in the other. The two can't meet along two different ways around the torus, since four radii are less than `r`. Each `B_j` meets at most `C` others.

So the graph is determined by

* the radii `R_j`, at most `Cr` values for each;
* which of the `B_j` meet: at most `(Cr³)^{CJ}` possibilities;
* for each pair that meets, the symmetry of `Λ`: at most `Cr³` possibilities, since the origins are not farther apart than `r`;
* for each name in the sets `B_j` with `R_j = 2.5`, the particle of `D` for which it stands, or the information that there is none. The other `B_j` contain no particle of `D`. These are at most `Cm` names, with at most `m+1 ≤ Cr³` possibilities each.

Indeed, two names stand for the same particle exactly if their sets meet and the symmetry takes one name to the other. Nothing is asked of the product of the symmetries along a closed chain of sets. Around a dislocation it is a translation of `Λ` and not 1, and this is part of the data.

## 3. The first part of the claim

Fix a dyadic class of costs, between `n'` and `2n'`. A configuration has the weight `z^N e^{-E}`, and with `z = κ^{3/2}e^{-6λ-f+g}` this is at most `(κ^{3/2}e^{-f+g})^N exp(-n' - Σ' w)`, where the last sum is over the bonds with an end in `V`; none of them is strained. Integrate first over the positions of the particles in `V`, for given `D` and given graph. By the weight bound this gives at most `exp(f|V| + Cm(log 2r)^C)`, if a factor `κ^{3/2}` is used for each of them. Then sum over the graphs, and integrate over the positions of the `m` particles in `D`: each one brings at most `r³κ^{3/2}e^{|f|}`, and `|f| ≤ C`. As `N ≤ Cr³`, the factor `e^{gN}` is at most `exp(Cκ^{1/4})`. With (1), the class has at most the weight

    Σ_{m ≤ Cκ^{-1}log^6(2r)n'} exp( -n' + Cm (log κr)^C + Cκ^{1/4} ) ≤ exp( -n' + Cκ^{-1}(log κr)^C n' + Cκ^{1/4} ) ≤ e^{-3n'/4},

for small `θ`, since `n' ≥ cκ log^{-6}(2r) ≥ κ^{1/2}` is large against `κ^{1/4}`. Sum over the classes with `2n' ≥ n`; starting them at `n` itself gives `e^{-n/2}`. ∎

## 4. Crystals without defects

If `n = 0` and the torus is not empty, every particle has 12 neighbours in fcc position. So the union of the cells is open and closed, and fills the torus. The number of particles is between `cr³` and `Cr³`.

**Upper bound.** The weight of these configurations is at most `Σ_N e^{gN} exp(C(log κr)^C)`. For choose one particle and call it `D`; the others are `V`. As in sections 2 and 3, with `m = 1`; the balls of radius 8 are now pieces of `Λ` around every particle. This counts crystals in all directions, and those that don't fit. The weight bound compares each of them with the best free energy `f`.

**Lower bound, for a torus that fits.** Let `N = 4m³` and consider only configurations close to the perfect crystal with bonds of length `1+τ*`. *Their weight is at least `exp(gN - C(log κr)^C)`.* First, `τ*` is small: `f_∞(τ) = -3κτ² + O(1)`, so `|τ*| ≤ Cκ^{-1/2}`, far below `η'`, and the bonds of this crystal are not strained. Second, `τ*` was taken at the side `√2m` and not at `r`. For `|τ| ≤ Cκ^{-1/2}` this changes `f_∞(τ)` by at most `exp(-cκ/log²(2r)) ≤ r^{-3}`, since only the cut-off of the springs depends on the side. So `f_∞(τ*) ≥ f - 2r^{-3}`, and below `f` may be used in place of `f_∞(τ*)`. Such a configuration can be labelled by the sites of the torus `Λ_N` in at most `48N` ways. So its weight, integrated, is at least `(48N)^{-1} (κ^{3/2}e^{-f+g})^N ∫ e^{-Σw} dx` over labelled positions. Write the displacements as `νv`, `ν = κ^{-1/2}`, and split off the mean of `v`. The integral over the mean gives more than 1. It remains to show

    log ∫_{mean 0} e^{-Σ_aU_a(D_av)} dv ≥ N f - C(log 2r)^C.                                                      (2)

Here the springs are those of the weight bound, and restricting to displacements without strained bonds changes the integral by at most a factor 2, since `D_av` has Gaussian tails and `r³e^{-cκ/log^6(2r)}` is small.

For (2) add `(s/2)|v|²` as in the proof of the weight bound, section 2. Let `Var^N_s` be the variance of `v_i` in the torus `Λ_N` with all modes and `Var_s` that in the infinite crystal. The mean of `v` is an independent Gaussian vector, so the part with mean 0 has `E_s|v_⊥|² = N Var^N_s - 3/s`. The logarithm in (2) minus `Nf` is the limit for `S → ∞` of

    -(3/2) log(2π/S) + (1/2)∫_0^S ( E_s|v_⊥|² - N Var_s ) ds.

Let `s_1 = C(log 2r)²r^{-2}`. For `s ≥ s_1` the ball of radius `r/4` around a site is much larger than `s^{-1/2}log 2r`. So `|Var^N_s - Var_s| ≤ min(r^{-50}, Cs^{-2})`, by section 4 of the proof of the weight bound, and this part is `-(3/2)log(2π/s_1)` up to a constant. For `s < s_1` use that the derivatives in `s` of `E_s|v_⊥|²` and of `N Var_s` are at most `C Σ_{k≠0}(|k|²+s)^{-2} ≤ Cr⁴` and `CNs^{-1/2}`, by Brascamp-Lieb. Integrating from `s_1` down, this part is at most `3 + C(r⁴s_1² + r³s_1^{3/2}) ≤ C(log 2r)^4`. This proves (2).

## 5. The second part of the claim

The weight `Z_c(z)` of the crystals without defects is continuous and increasing in `z`. By section 4 it is below 1 for `g = -C(log κr)^C r^{-3}` and above 1 for `g = C(log κr)^C r^{-3}`, if `C` is large. So there is an activity in between with `Z_c(z) = 1`, the weight of the empty torus. There `|g|r³ ≤ κ^{1/4}` for small `θ`. By part 1, with the smallest possible `n`, everything else has at most the weight `exp(-cκ/log^6(2r)) ≤ e^{-κ^{1/2}}`. ∎
