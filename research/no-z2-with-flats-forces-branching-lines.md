---
rg: 2
id: no-z2-with-flats-forces-branching-lines
kind: claim
title: A finite locally CAT(0) 2-complex with a flat upstairs and no Z^2 in its group has three half-planes along one line, and no element pushes that line straight sideways
---

Let `X` be a finite connected 2-complex with a piecewise Euclidean metric that is locally CAT(0), let `X~` be its universal cover and `Gamma = pi_1(X)`.

**Theorem.**

1. If `X~` contains a flat plane and `Gamma` does not contain `Z^2`, then there are a line `l` in the 1-skeleton of `X~` and three closed half-planes `H_0, H_1, H_2` with boundary `l`, any two of which meet exactly in `l` and form a flat plane.
2. Let `l` be a line of `X~` and let `g != 1` in `Gamma` move every point of `l` to the nearest point of a line `g l` parallel to `l`. Then `Gamma` contains `Z^2`.

So in a counterexample to `flat-closing-in-dimension-two` flats must branch along straight lines, and different parallels of such a line `l` look different: if two of them, both in the 1-skeleton, run over the same bi-infinite edge path of `X`
with matching positions (nearest points over the same point of `X`), then `Z^2` appears.

Part 1 is known: it combines Wise's Flat Triplane Theorem (a proof is in Hruska, Geom. Topol. 8 (2004); statement in Hruska and Kleiner, https://arxiv.org/abs/math/0411232, Section 1.3: a cocompact CAT(0) 2-complex has isolated flats or contains a triplane, which is three half-planes glued along their boundary)
with the fact that isolated flats are periodic. A short direct proof is given for completeness. For tilings, part 1 corresponds to the theorem of Boyle and Lind that an infinite `Z^2`-subshift has a nonexpansive direction. We found no earlier statement of part 2, but its proof is standard.
