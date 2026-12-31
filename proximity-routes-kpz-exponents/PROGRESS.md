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
* `Grid.lean`, `Peierls.lean`, `Forest.lean`: counting connected sets of squares, connectedness of
  boundaries on the grid, tails of clusters of rare bad squares, the forest of useful pairs.
* `Blocks.lean`, `Assembly.lean`, `LinearBound.lean`: **Theorem 1 of Part 1**
  (`Linear.exists_linear_route`, `Linear.exists_linear_bound`): between the points nearest to `y`
  and `z` there is a route of length at most `K (|y - z| + t)` except with probability
  `B exp (-c t)`, for every network covered.
* `Measurability.lean`: the length of a shortest route is a random variable.
* `Moments.lean`: it has two moments, and its mean is at most `C r` (`Linear.exists_moment_bound`).
* `Solution.lean`: `exists_poissonProcess`; `kpz_of_openBounds` (the statement follows from the
  bounds, existence of shortest routes and the second moment between nearest points being proved).

## Open

`OpenBounds` in `Solution.lean`: `LengthBounds` and `WanderingOrder` between the nearest points,
`LengthOrder` and `WanderingOrder` with the two points added, and the constant `mu > 1`. This is the
content of chapters 1 to 4 of the written proof. No published theorem may be assumed instead.

## Next steps

1. Theorem 1 with the points `0` and `r` added (the cluster must contain the squares within five of
   theirs, and distances from the added points must be shown to be different); measurability and
   second moment for that case.
2. Existence of `mu`, from subadditivity and the linear bound, and `mu > 1`.
3. Chapter 1 (fences need a simple closed path around a point, the cut map, Proposition 8.1), then
   chapters 2 to 4. Chapter 3 uses that K_{3,3} is not planar, which Mathlib does not have.
