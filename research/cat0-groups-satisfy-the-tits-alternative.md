---
rg: 2
id: cat0-groups-satisfy-the-tits-alternative
kind: claim
root: true
title: "Every subgroup of a group that acts properly and cocompactly on a CAT(0) space is virtually abelian or contains a nonabelian free group"
distinct_from:
  cat0-subgroups-with-a-law-are-virtually-abelian: "That page proves the statement up to every finite length of relations; this one asks for one pair that is really free."
  finite-rank-graphs-satisfy-strong-tits-alternative: "That page proves the alternative for mapping class groups of graphs; this one asks for it for groups acting on CAT(0) spaces."
---

**OPEN (16 December 2026).** Let `G` act properly and cocompactly by isometries on a proper CAT(0) space `X`, and let `H` be a subgroup of `G`. Is `H` virtually abelian, or does it contain a nonabelian free group? Solvable subgroups of `G` are virtually abelian, so "virtually solvable" would be the same question.

**Who asked.** The question is in Bestvina's list *Questions in geometric group theory* and in Bridson's *Problems concerning hyperbolic and CAT(0) groups* (Question 7.1 there, as cited by Osajda and Przytycki, [arXiv:2110.01845](https://arxiv.org/abs/2110.01845)).

**What is known.** Cube complexes of finite dimension (Sageev and Wise). Dimension two (Osajda and Przytycki, same paper). `H` amenable (Adams and Ballmann). `H` a torsion group: then `H` is finite (Hou, Izeki, Ji, Karlsson and Wu, [arXiv:2603.26158](https://arxiv.org/abs/2603.26158), September 2026). `H` with a law: `cat0-subgroups-with-a-law-are-virtually-abelian`. We found no proof and no counterexample in general.

Notation: `bd X` is the boundary with the visual topology, in which it is compact; `T(x,y)` is the Tits distance, which is lower semicontinuous. The *pi-convergence* of Papasoglu and Swenson says: if `g_i` are different elements of `G` with `g_i x -> p` and `g_i^(-1) x -> n`, then points `y` with `T(n,y) >= pi - e` move into every neighbourhood of the Tits ball `B(p,e)`, uniformly on visually compact sets where `T(n,.) > pi - e`.

## Attempts

Suppose that `H` has no nonabelian free subgroup and is not virtually abelian, and take `X` with flats of the smallest possible dimension. Then `H` can be chosen finitely generated. By the proof of the page on laws it fixes no point of `bd X`, it has positive drift, and for every `r` it has a pair without relations of length at most `r`.

### Road 1 (yes): random walk and ping-pong. Breaks when small errors add up.

*What works.* Two independent random elements of length `m` give a path that is geodesic up to an error `o(m)` at each corner. So words of bounded length are nontrivial.

*Where it breaks.* A corner has an angle `pi - e` with `e > 0` small, not `pi`. In a plane a closed polygon with long sides and angles `pi - e` has about `2 pi / e` corners. The number of corners in a relation is not bounded, so no choice of `m` is enough. The same happens on the boundary: if `T(g^-, y) >= pi - e`, then powers of `g` bring `y` near the ball `B(g^+, e)`, not near the point `g^+`, and the next element adds its own error.

*What would repair it.* A gap in the Tits distance.

**Gap criterion.** Let `L` be a closed `H`-invariant subset of `bd X`, let `g, h in H` be hyperbolic with ends `g^+, g^-, h^+, h^-` in `L`, and let `0 < e < pi`. Suppose that each of these ends is the only point of `L` within Tits distance `e` of it, and that `T(g^i, h^j) > pi - e` for all signs. Then `g^N` and `h^N` generate a free group of rank 2 for large `N`.

*Proof.* Let `A` and `B` be disjoint closed neighbourhoods in `L` of `{g^+, g^-}` and `{h^+, h^-}`, so small that `T(g^i, .) > pi - e` on `B` and `T(h^j, .) > pi - e` on `A`; this is possible by lower semicontinuity. If `g^(m_k) y_k` stays outside the interior of `A` for some `y_k in B` and `|m_k| -> infinity`, then a limit point lies in `L` and in `B(g^+, e)` or `B(g^-, e)`, so it is `g^+` or `g^-`, a contradiction. So `g^m B` lies in `A` for all large `|m|`, and likewise `h^m A` lies in `B`. Now use ping-pong. []

In symmetric spaces and buildings the gap comes from types: `L` can be taken in one type, and points of one type have discrete Tits distances. For rank one elements the ends are isolated in all of `bd X`. A general CAT(0) space has no types. The gap also depends on `L`: let a free group act on a hyperbolic plane as a convex cocompact group with limit set `C`, and on `R^2` by rotations with dense image. In the boundary of the product, a set `C x S^1` at a fixed angle strictly between the two factors is closed, invariant and minimal, and no point of it is isolated in the Tits metric. The set `C` itself has a gap.

### Road 2 (yes): invariant measures and minimal sets on the boundary. Breaks between pointwise and uniform.

*What works.* The proof of Adams and Ballmann needs amenability only for this: every nonempty closed `H`-invariant subset of `bd X` carries an `H`-invariant probability measure. Then the average of the Busemann functions is constant on a minimal convex `H`-invariant set, so almost all of them are affine there. This splits off a flat factor, and after repeating the argument the whole set is a flat. So it would be enough to find such measures for a group without free subgroups. A group without free subgroups need not be amenable, so they must come from the geometry.

*The minimal sets.* Take pointwise limits of elements of `H` on `bd X`. They do not increase the Tits distance. (Guralnik and Swenson, [arXiv:1102.3138](https://arxiv.org/abs/1102.3138), use them for `H = G` and show that one of them maps `bd X` into the boundary sphere of a flat.) Among them choose a minimal idempotent `u`, and let `D = u(bd X)`. The limits `u v u` form a group of isometries of `D`. If `D` has circumradius at most `pi/2`, this group fixes a point `c in D` (Caprace and Lytchak). Then the closure `L` of `H c` is a minimal set, and there is a net `h_i` in `H` with `h_i y -> c` for every `y in L`.

*Where it breaks.* This convergence is pointwise. Ping-pong needs an open set `V` in `L` whose closure goes to a point uniformly. With such a `V`, `H` contains a free subsemigroup of rank 2, since two disjoint open parts of `V` both contain a translate of the closure of `V`. Pointwise convergence alone is too weak in general: under `z -> z + 1` every point of the circle `R` with infinity added goes to infinity, but the images of a closed arc around infinity fill the circle. On sets that are compact in the Tits metric pointwise convergence is uniform, because the limits are 1-Lipschitz; but a Tits ball in `bd X` is usually not compact in this metric. On the circle, in the theorem of Margulis, the order saves the argument: an arc is controlled by its two end points. In `bd X` nothing replaces the order.

Roads 1 and 2 stop at the same place: the points of `L` that are very close to `c` in the Tits metric.

### Road 3 (no): a monster inside a CAT(0) group. Breaks because nobody can glue one in dimension three.

*What is forbidden.* Infinite torsion groups; all groups with a law, so all infinite groups of bounded exponent; amenable groups that are not virtually abelian; groups that are not exact, by `every-cat0-group-is-exact`. Cocompactness also gives this: up to conjugacy there are finitely many pairs `a, b in G` that move a common point by at most `R`. So there is a number `f(R)` such that each such pair with a relation has one of length at most `f(R)`. A counterexample must use pairs with `R -> infinity`.

*What is not forbidden by this.* Limits of hyperbolic groups in which new relations appear at larger and larger scales, for example torsion-free Tarski monsters (Olshanskii) with sparse relations: in them every two elements that do not commute generate the whole group, so `g^N` and `h^N` never generate a free group. They have pairs without short relations, as the theorem on laws demands.

*How near one can come.* Sapir, *A Higman embedding preserving asphericity*, J. Amer. Math. Soc. 27 (2014), embeds such monsters in groups with a finite aspherical presentation.

*Where it breaks.* The complex of that presentation is two-dimensional, and by the theorem of Osajda and Przytycki it cannot carry a CAT(0) metric of the usual kind with finitely many shapes. So one needs a compact locally CAT(0) complex of dimension at least 3 whose finitely many cells produce new relations at every scale. The rules we know for controlling curvature in dimension 3 and more use walls (cube complexes) or types (buildings). There the alternative is known, or the gap criterion is within reach. We have no third rule, and no proof that there is none.

**Status of this section.** The gap criterion and the remarks on minimal sets were proved here by hand on 16 December 2026 and have not had a second reader.

## The statement that is missing

Let `H` be a finitely generated subgroup of `G` that fixes no point of `bd X` and preserves no flat. *Are there a closed `H`-invariant set `L` in `bd X`, a number `e > 0` and hyperbolic elements `g, h in H` as in the gap criterion?* A yes answers the whole question. Two smaller questions on the way:

1. The same when `X` has no flats of dimension 3.
2. Is there a finitely generated group without nonabelian free subgroups that acts by isometries, properly or not, on a complete CAT(0) space of finite dimension with positive drift? An example would show that Road 1 needs properness.
