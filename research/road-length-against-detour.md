---
rg: 2
id: road-length-against-detour
kind: claim
title: "To keep every detour below a fraction eps, a road network on the plane needs length of order eps^(-3/4) per town, for random towns and for the worst towns alike; in dimension d the exponent is (d^2-1)/(2d)"
---

**In plain words.** Towns are spread over the plane, about one per unit of area. You build roads so that between any two towns the way by road is at most a fraction `ε` longer than the straight line. Roads may cross and branch anywhere. How much road per town do you need when `ε` is small? The answer is `ε^(-3/4)`, up to a constant factor. It is the same for randomly placed towns and for the most unfavourable placement. In short: joining all pairs of towns up to distance `ε^(-1/4)` by straight roads costs about this much, and nothing can be essentially cheaper.

**Asked by** David Aldous, [The stretch-length tradeoff in spatial networks](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html), on a public list of open problems, from the paper D. Aldous and T. Lando, *The stretch-length tradeoff in geometric networks: average case and worst case study* (Math. Proc. Cambridge Philos. Soc. 159, 2015, arXiv:1404.2653). They ask whether there is an exponent `α` with `Ψ(s) ≍ (s-1)^(-α)` as `s ↓ 1`, and in the introduction of the paper they suggest that it may be the same for all versions of the problem. Aldous asked again in a [talk of October 2023](https://www.stat.berkeley.edu/~aldous/Talks/spatial_2023.pdf).

**Status.** Proved in `road-length-against-detour-proof`. The proof was written by an AI agent. A second one, who had seen none of it before, checked every step and found it correct after small changes, which are made here. No human has refereed it. A separate search (16 December 2026) found no earlier statement of the exponent, but it found that the main idea of the lower bound is in print: see "What was known before". arXiv's own search, on 17 December 2026, showed no earlier answer either. MathSciNet, Google Scholar and MathOverflow were not searched.

## Statement

Fix a dimension `d ≥ 2`. A **network** on a finite set `P` of points in `R^d` is a finite union of line segments that contains `P`. Its **stretch** is the largest value of (shortest way inside the network) / (straight distance) over all pairs of points of `P`. For `s > 1` let `L(P,s)` be the smallest length of a network on `P` with stretch at most `s`. A **graph network** may only use segments between two points of `P`, and one cannot change roads where two of them cross.

Put `α_d = (d^2-1)/(2d)`, so `α_2 = 3/4` and `α_3 = 4/3`. The constants `c, C > 0` depend only on `d`, and `0 < ε ≤ 1`.

1. **Every configuration.** Any `n` points in a cube of volume `n` satisfy `L(P, 1+ε) ≤ C ε^(-α_d) n`.
2. **Random points.** For `n` independent uniform points in a cube of volume `n`, and `n ≥ n_0(ε)`, the mean of `L(P, 1+ε)` is at least `c ε^(-α_d) n`. The same bound holds with probability at least `1 - exp(-c(ε) n)`.
3. **Random points, graph networks.** On the Poisson process of rate 1 in `R^d` there is a translation invariant graph network with stretch at most `1+ε` and mean length at most `C ε^(-α_d)` per unit volume.
4. **The square grid.** For the `n × n` piece of the integer lattice in the plane and `n ≥ C ε^(-1/4)`, `c ε^(-3/4) n^2 ≤ L(P, 1+ε) ≤ C ε^(-3/4) n^2`.

In the notation of Aldous and Lando, items 1 and 2 for `d = 2` say

`Ψ^ave(s) ≍ Ψ^worst(s) ≍ (s-1)^(-3/4)` as `s ↓ 1`.

So the exponent exists, and it is `3/4` in both cases.

## One exponent for all versions? Three times yes, once no

| plane | average case | worst case |
|---|---|---|
| roads may branch anywhere | `3/4` (items 1, 2) | `3/4` (items 1, 2) |
| graph networks, crossings cannot be used | `3/4` (items 2, 3; length per unit area on the Poisson process) | `3/2` (Tóth) |

The last entry is a theorem of Csaba D. Tóth, *Minimum weight Euclidean (1+ε)-spanners* (European J. Combin. 118, 2024, arXiv:2206.14911). In dimension `d` the exponent there for the worst case of graph networks is `(d^2-1)/d`, exactly twice `α_d`. So in this one case, when crossings cannot be used, the exponent is a different one: Tóth's example has towns packed on two short facing lines, and without junctions each pair needs its own road.

Aldous and Lando also consider graph networks in which a driver may change roads where two roads cross. Then the average case is again `3/4`, by items 2 and 3. In the worst case Tóth's lower bound does not apply, and we only know that the length is between the orders `ε^(-3/4)` and `ε^(-3/2)`.

## Why it is true

Let `ℓ = ε^(-1/4)` in the plane. A route between two towns at distance `D` with detour at most `εD` has two properties. It stays in a strip of width about `√ε D` around the straight line. At least half of it runs in the direction of that line, up to an angle of about `√ε`.

**Lower bound.** For `D = ℓ` the strip has area `ℓ · √ε ℓ = 1`. So a fair share of the pairs at distance about `ℓ` have no other town near their strip. Two such lonely pairs cannot share their well-directed halves: they would have to be in the same strip. So each of them owns a piece of road of length about `ℓ/2`. There are about `ℓ^2` such pairs per town, which gives `ℓ^3 = ε^(-3/4)`. Aldous and Lando used only the places where routes cross a line, and got `3/8`. The gain comes from using the directions of the roads. This idea is due to Bhore and Tóth (STACS 2021), who used it for points on two opposite faces of a cube; here it is applied to lonely pairs of random points.

**Upper bound.** Take about `ε^(-1/2)` directions. For each direction lay parallel roads at distance `√ε ℓ` from each other, with gentle ramps of length `ℓ` between neighbouring roads. Give every town, for each direction, a gentle ramp of length about `ℓ` to the nearest of these roads. Both parts cost `ℓ^3` per town. Any two towns at distance more than a constant times `ℓ` are now joined by a route that never turns away from the straight line by more than a constant times `√ε`. Its detour is a constant times `ε`. Closer pairs are served by smaller copies of the same system, or by direct roads where there are few towns. The costs of the smaller copies form a geometric series.

**All scales at once.** For every small `α`, `least-road-for-nearly-straight-random-networks` builds in the plane one random network with detours of order `α` that has this order of length at every scale at once and looks the same at every scale. In it two routes that meet twice agree in between. Up to a constant factor this answers question 4 (i) of Aldous on scale-invariant networks, for detours near 0. The count of the roads is the same as in the upper bound here; the rule for the routes is different.

## What was known before

* Aldous and Lando (2015), in the plane: exponent between `3/8` and `3/4` in the average case, between `3/8` and `5/4` in the worst case. The upper bound `3/4` in item 2's setting is theirs.
* S. Bhore and C. D. Tóth, *Light Euclidean Steiner spanners in the plane* (SoCG 2021, arXiv:2012.02216): a network of length at most `C/ε` times the shortest spanning tree. This gives the exponent `1` as an upper bound in the worst case, since a spanning tree has length at most a constant times `n`.
* **The method of the lower bound, and the lower bound in the worst case.** S. Bhore and C. D. Tóth, *On Euclidean Steiner (1+ε)-spanners* (STACS 2021, arXiv:2010.02908) and *Euclidean Steiner spanners: light and sparse* (SIAM J. Discrete Math. 36, 2022, arXiv:2206.09648), prove that at least half of a route with small detour is nearly parallel to the straight line (Lemma 3 in the first, Lemma 4 in the second paper), and that these halves are disjoint for different pairs if no other points are near (proof of Theorem 1 in both). For two grids of `ε^(-(d-1)/2)` points on opposite faces of a unit cube they get length at least `c ε^(-(d-1))`. If one fills space with copies of this example and scales to one point per unit volume, the length per point is of order `ε^(-α_d)`. So the lower bound for the **worst** case follows from their theorem in two lines, though we did not find it stated. Not found in print: the lower bound for random points, the upper bound in item 1 (in the plane the best was the exponent `1`), and item 4.
* Haoyu Wang, in a [note linked from Aldous's page](https://www.stat.berkeley.edu/~aldous/Papers/lando_wang.pdf), improves the explicit worst-case bounds at `s = 2, 3/2, √2`. The exponent is not discussed.
* Tóth (2024) leaves two questions "for future work": the least length for `n` points in the unit cube, and for the integer lattice, when junctions are allowed. Item 1 with item 2 answers the first in every dimension: the worst case is of order `ε^(-α_d) n^(1-1/d)` in the unit cube. Item 4 answers the second in the plane. The lower bound in item 4 uses the observation of Aldous about primitive lattice vectors.

## What is still open

1. **A limit instead of an order.** Does `ε^(3/4) Ψ^ave(1+ε)` converge as `ε → 0`? One expects yes: stretching by `ε^(-1/4)` along a direction and shrinking by the same factor across it keeps the Poisson process and turns the condition on routes into one without `ε`.
2. **Good explicit numbers** for fixed `s`, the other half of Aldous's question. The constants here are far from the best.
3. **The lattice in dimension 3 and more**, with junctions.
4. **The worst case for graph networks whose crossings can be used** (see above): is the exponent `3/4` there, too?
5. **Graph networks on the square grid,** crossings not used. Tóth has `ε^(-3/4)` from below and `ε^(-1) log(1/ε)` from above.

## Attempts

* *First road for the lower bound:* count the crossings of a line and also sort them by direction. This works, but the version with lonely pairs is shorter and needs no integral geometry.
* *First road for the worst case in the plane:* give each town a fan of `ε^(-1/2)` straight roads of length `ℓ` and lay full lines without ramps. Two routes that start at the two towns and bend to the same side must then cross, so this proves item 1 for `d = 2` in a few lines. It breaks in dimension 3, where two curves miss each other. The ramps between neighbouring roads repair this.
