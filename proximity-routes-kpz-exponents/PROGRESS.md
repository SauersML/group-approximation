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
* `Law.lean`: all Poisson processes have the same law.
* `Rate.lean`: stationarity, subadditivity; the rate `mu` with `mu r <= E D_r` (`Rate.exists_rate`).
* `FastPaths.lean`, `MuGtOne.lean`: `mu > 1`, Lemma 7.0 of chapter 2 (`Fast.exists_mu`).
* `Winding.lean`: replaces the theorem of Jordan. A closed walk need not be simple; "inside" means
  that it turns around the point. A route of the network which goes from a point inside to a point
  outside passes through a point of the walk (`Winding.route_meets`).
* `Solution.lean`: `exists_poissonProcess`; `kpz_of_openBounds`.

Chapter 1:
* `Good.lean`, `GoodProb.lean`: good squares, Lemma 3.1.
* `Fence.lean`, `FenceWalk.lean`: rings, Lemma 4.1 (short edges, locality, fence, way out).
* `Cells.lean`: Lemma 2.1. `Irregular.lean`: section 5, probability that a ring is bad.
* `CutMap.lean`: section 6, the cut map and its cost.
* `IrregularProb.lean`: statement (5.1), a cell is rarely irregular.
* `CutFence.lean`, `CutWay.lean`: Lemma 6.1, fences in the cut map.
* `Connections.lean`: Lemma 6.2 (`Cut.exists_connections`). The route is not crossed with the
  fences as in the paper: both clamped end vertices are joined to their fences directly.
* `Reroute.lean`: first step of Lemma 7.1, costs on or outside a fence hardly change when the
  points inside it change (`Cut.Twin.cheap_outer`).

Section 7 and the tools of Proposition 8.1 (added 12-31, second session):
* `Contacts.lean`: walks cut at a cost (`walk_split`), costs across a changed fence
  (`Twin.near`), two sources with delays (`Sources`, `pot`, `toRight`, `best`, `Contact`,
  `Special`), **Lemma 7.1** (`Pair.erase`). Contacts use strict inequalities and a real radius.
* `CutMeas.lean`: walks of bounded cost are an event (closed projection over the vertices, so no
  reduction of walks is needed); `level` is a measurable form of `d` and `toRight`; the cut map of
  a Poisson process is connected a.s. (`ae_connected`).
* `ContactMeas.lean`: contacts and the exceptional case are events up to the null set where the map
  is not connected (`exists_measurable_contact`, with random delays, for product with `c`).
* `Mix.lean`: inside from one sample, outside from another, is a Poisson process (`isPoisson_mix`).
* `Erase.lean`: **Corollary 7.2** (`exists_erase_bound`), for fixed delays.
* `Relabel.lean`: exploration and copy for independent contents (`Relabel.lintegral_final`): the
  abstract form of the coupling of Proposition 8.1 and of statement (8.1) (take for `ρ` Dirac
  measures outside the disc).
* `Tiles.lean`: a Poisson process is the gluing of independent contents of unit squares
  (`Law.isPoisson_glue`); `Law.tileLaw`.
* `Shift.lean`: the cut map commutes with vertical shifts, so all sources on the left face have the
  same law of the cost to the right face (`lintegral_toRight_shift`); `integral_min_delay` is the
  integral over the delay used at the end of Proposition 8.1.

All of the above builds in `[library]` mode (commit e2c03d31bf).

## Open

`OpenBounds` in `Solution.lean`: `LengthBounds` and `WanderingOrder` between the nearest points,
`LengthOrder` and `WanderingOrder` with the two points added. This is the content of chapters 1 to 4
of the written proof. No theorem may be assumed instead.

## Next steps

1. Proposition 8.1. Work on `ℤ × ℤ → Law.Config` with `infinitePi tileLaw`, points `Law.glue c`.
   Note that the squares of `Tiles` are `[q, q+1)`, the same as the cells of the paper (check
   `Cells.xc`). Define the exploration as a `Relabel.Strategy` (source = next cell chosen from the
   revealed contents, target = the cell, or the cell above for label A, `none` if taken), prove it
   measurable and `Fresh`, and that `Relabel.final` then agrees with the old map moved by `e₂` on
   copied cells (paper, "Copied cells"). The new process is `glue (final σ c z)`; its law is given
   by `lintegral_final` with `J = univ`, `ρ = tileLaw`. Then the new route along fences and the
   identity for `∫ U dc`. `J(h) = ∫ Σ_q P(∃ j, sa j ≤ h ∧ Touch j q h (h^6)) dc`; to use it with
   Corollary 7.2 sum `exists_erase_bound` over `q` and integrate over `c`.
2. Chapters 2 to 4. The parity argument of chapter 3 uses `Winding`, with a formula for the jump
   across an edge.
3. The two points added at 0 and r: from the nearest points, by fences; no second linear bound.
4. `formalization.yaml`, the statement in the form of `Challenge`, and a current comparator file
   (the present one names a theorem which is not declared).
