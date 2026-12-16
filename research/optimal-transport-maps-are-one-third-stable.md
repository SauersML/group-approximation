---
rg: 2
id: optimal-transport-maps-are-one-third-stable
kind: claim
title: "Quadratic optimal transport maps from the uniform measure on a convex body in dimension at least two to targets in a fixed compact set depend on the target with Hoelder exponent 1/3 for the 2-Wasserstein distance, and no larger exponent holds in general (OpenAI)"
---
**ESTABLISHED (literature import)** by `optimal-transport-maps-are-one-third-stable-via-openai`. The theorem is due to
OpenAI, [*Sharp One-Third Stability of Brenier Maps*](https://github.com/openai/math/tree/main/preprints/Sharp-One-Third-Stability-of-Brenier-Maps-September-25-2026), 25 September 2026.

**In plain words.** One wants to move sand that is spread evenly over a convex body into another given shape, with the least total cost, where the cost is the square of the distance. How much does the best plan change if the target changes a little? At most by a constant times the cube root of the change, and no larger power than one third would be true in general.

**Statement.** Let `d >= 2`, let `K` in `R^d` be a compact convex set with nonempty interior, `r` the uniform probability measure on `K`, and `Y` in `R^d` compact and nonempty. For a Borel probability measure `m` on `Y` let `T_m` be the map that carries `r` to `m` with the least integral of `|x - T(x)|^2`; it is unique up to sets of measure zero. Then there is a constant `C`, depending only on `K` and `Y`, such that for all such `m` and `m'`

`||T_m - T_m'|| <= C W_2(m, m')^(1/3)`,

with the norm of `L^2(r)` and the 2-Wasserstein distance `W_2`. No exponent larger than `1/3` is possible in general, not even for `K = Y = [-1, 1]^d` and targets that consist of three points.

**History, as told in the paper.** Merigot, Delalande and Chazal had bounds with one constant for all targets, and Delalande and Merigot the exponent `1/6` for the 1-Wasserstein distance. Cazelles, Pauwels and Portales have `1/5`, and a sharp estimate with exponent `1/4` for that distance is by Merigot, as Han and Zhu report. For the 2-Wasserstein distance the exponent `1/3` was known in a special case: Divol, Niles-Weed and Pooladian have it for regular source densities and targets of finitely many points, with a constant that depends on the number of the points, their masses and their position. New is one constant for all targets in a fixed compact set. Letrouit showed that more than `1/3` is impossible for a certain body that is not convex, and conjectured `1/2` for convex bodies. The theorem disproves this conjecture.

**What it gives us.** No page here depends on it yet.

**Not said.** The theorem is about the uniform measure on a convex body. If source and target have Hoelder continuous densities that are bounded below, on suitable uniformly convex domains, the exponent `1` is known (Caja-Lopez, Delgadino and Kitagawa, preprint of 2026); this does not contradict the theorem.
