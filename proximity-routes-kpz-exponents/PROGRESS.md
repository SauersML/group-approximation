# Progress

State: unfinished. Use `[library proximity-routes-kpz-exponents]`.

## Layout

`Challenge.lean` imports `Defs.lean` and states `KPZStatement` and `PoissonProcessExists` as
propositions, without `sorry`, so that `[library]` mode checks every file. `Solution.lean` imports
it. For `[build-only]` and the registry this must be turned back into theorems with `sorry` in a
Challenge that imports only Mathlib, and `comparator-*.json` must name those theorems.

## Done (no `sorry` anywhere)

* `Poisson.lean`: a planar Poisson process of rate 1 exists.
* `Campbell.lean`: joint law of the numbers of points in disjoint sets (`map_counts`); formula of
  Campbell and Mecke for tuples of different points (`IsPoissonProcess.campbell`).
* `Chains.lean`: almost surely no infinite descending chain (`ae_noChain`, replaces Lemmas 1 and 2
  of Part 1 for connectivity); RNG connected (`rng_reachable_of_noChain`); almost surely every
  network is connected, also with added points, and shortest routes exist (`ae_exists_shortest`).
* `Geometry.lean`: inclusions of the networks; statement (1.1) for templates and Delaunay.
* `Routes.lean`, `Void.lean`: routes, shortest routes, nearest points, void probability.
* `SmallBall.lean`: `small_ball_sum`, which replaces the Berry-Esseen theorem in Theorem 7.1 of
  chapter 4 (Mathlib has the central limit theorem but no Berry-Esseen; no hypothesis is needed).
* `Independence.lean`: the points in a region and outside it are independent (`indepFun_counts`).
* `Planarity.lean`: almost surely general position (`ae_generalPosition`), and then two Delaunay
  edges with four different ends are disjoint (`delaunay_edges_disjoint`). Not stated: edges with
  one common end meet only there; general position after adding the points 0 and r.
* `Solution.lean`: `exists_poissonProcess`; `kpz_of_openBounds` (the statement follows from the
  bounds, the existence of shortest routes being proved).

## Open

`OpenBounds` in `Solution.lean`: for both kinds of end points, `LengthOrder` and `WanderingOrder`.
This is the content of the written proof. No published theorem may be assumed instead.

## Next steps

1. Theorem 1 of Part 1 (linear route lengths with exponential tails). Still needed: the bound of
   Lemma 1 with a rate (chains of length `L / (12 s)`; `factorial_mul_volume_descSteps` and
   `measure_exists_tuple_le` give it), good squares (Lemma 2, uses `indepFun_counts` and
   `rng_reachable`), counting connected sets of squares, the forest of useful pairs (Lemma 3, mostly
   deterministic), and the holes of a connected set of squares (plane topology on the grid).
2. Chapter 1 (fences need a simple closed path around a point, the cut map, Proposition 8.1), then
   chapters 2 to 4. Chapter 3 uses that K_{3,3} is not planar, which Mathlib does not have.
