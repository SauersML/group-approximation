---
rg: 2
id: three-marginal-coulomb-cost-without-optimal-maps
kind: claim
title: "Some smooth compactly supported probability density on R^3 has no optimal pair of measure-preserving maps for the Coulomb cost of three particles, although such maps come as close as one likes to the optimal cost (OpenAI)"
---
**ESTABLISHED (literature import)** by `coulomb-cost-without-optimal-maps-via-openai`. The theorem is due to
OpenAI, [*A counterexample to the Monge ansatz for the three-marginal Coulomb cost*](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026), 25 September 2026.

**In plain words.** Three electrons repel each other, and each of them is distributed in space in the same given way. How must their positions depend on each other to make the mean repulsion as small as possible? One would like the first position to determine the other two. For some densities, even very smooth ones, no such rule is the best; the best arrangement needs a choice by chance. But rules come as close to the best value as one likes.

**Statement.** For three points let `c(x, y, z) = 1/|x - y| + 1/|x - z| + 1/|y - z|`, and `c = +oo` if two of them coincide. For a probability measure `m` on `R^3` let `E(m)` be the infimum of the mean of `c` over all probability measures on `(R^3)^3` whose three marginals are `m`.

There is a density `w >= 0` with integral one, such that `w` and its square root are smooth with compact support, with the following properties for `m = w dx`.

1. `E(m)` is finite and is attained by some probability measure on `(R^3)^3` with marginals `m`.
2. For all Borel maps `S, T` from `R^3` to `R^3` that preserve `m`, the integral of `c(x, S(x), T(x))` against `m` is strictly larger than `E(m)`; it may be infinite.
3. The infimum of these integrals over all such `S, T` is `E(m)`.

The same is true on `R^d` for every `d >= 2` with `|x - y|^(-s)` in place of `1/|x - y|`, for every `s > 0`; the density may depend on `d` and `s`.

**History, as told in the paper.** The description by maps comes from the theory of strictly correlated electrons (Seidl, Gori-Giorgi and Savin). For two particles Cotar, Friesecke and Klueppelberg proved that an optimal map exists and is unique if the density is absolutely continuous. On the line Colombo, De Pascale and Di Marino had optimal maps for each number of particles, for measures without atoms and with finite cost. That maps always reach the optimal value in the limit was proved by Colombo and Di Marino for all measures
without atoms. Pass had optimal measures not given by maps for radial densities, which does not exclude other optimal ones given by maps. Colombo and Stra had radial densities for which certain prescribed maps are not optimal, and Bindini, De Pascale and Kausamo smooth densities for which none of four prescribed maps is optimal, for the cost that remains in the plane after minimizing over the angles. Friesecke still named the question for three particles in `R^3` as open in January 2026. The construction adapts one of Gerolin, Kausamo and Rajala, who had shown that optimal maps need not exist for another cost, minus the sum of the squared distances.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper does not claim that the density is that of the ground state of electrons in some potential.
