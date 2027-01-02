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

**Proposition 8.1 (added 12-31, third session):**
* `Bypass.lean`: the new route along fences (`Cut.bypass`).
* `Walks.lean`: walks split into steps within cells.
* `Explore.lean`: the exploration as a `Relabel.Strategy`; `Revealed.lean`: labels are right, every
  cell near the map is revealed, copied contents arrive at their places.
* `Copy.lean`: copied cells, charged cells, pointwise bound (`Explore.min_moved`).
* `Laws.lean`: law after the exploration; resampling inside a disc.
* `Charge.lean`: a cell is rarely charged (`Explore.exists_charge_bound`, by Corollary 7.2).
* `MoveOne.lean`: expectation and the integral over the delay.
* `Prop81.lean`: **Proposition 8.1**, `Explore.exists_move_one`. It is stated for the process
  `Law.glue c` under `Explore.P0` (all Poisson processes have the same law, `Law.map_conf_eq`).
  `F c a` is the cost from `(0, a)` to the right face of the strip of width `N > 0`.
  The bound is over scales `L` with `R = sa L`: `R^5 exp(-sc (L-3)^2 / 4)` times
  `contactInt a b L + R^22`, where `contactInt` integrates over `|t| <= K (|a-b|+1)` the sum over
  cells of the probability of `Reg` at scale `L` and `Contact` at distance `R^7`, tolerance `R^42`.
  Chapter 3's `J(h)` should be at least this (`contactInt L <= J(sa L ^ 7)`).

All of the above builds in `[library]` mode (commit efe6235487).

## Chapter 2 (folder `ProximityRoutesKPZ/Ch2/`, lemma list in PLAN.md): §§1-2 done, §§3-7 open

Green in `[library]` mode at commit 10fb9753fb:
* `ExpNorm.lean`: `ExpBound P X a` (`|X|_1 <= a`), `expNorm`, triangle, maximum of N, tail, moment
  and linear-tail criteria, the infimum is attained.
* `Deviation.lean`: rotation invariance, `map_T_eq`; `tau`, `qdev`; `q(s) <= C s`
  (`exists_expBound_dev`); `E T_s >= s`, `E T_s / s -> 1` (`exists_mu_dev`).
* `Local.lean`: statement (1.1) (`Linear.exists_linear_route_all`): one exponentially rare event
  for all vertices within distance 1 of two places, and the points nearest to them.
* `Records.lean`: `Mq`, `Rq`, `IsRecord`, `R = o(t)`, records, the iteration of Proposition 3.3
  (`exists_ratio_bound`), Corollary 7.2 from Propositions 7.1 and 3.3 (`many_records`).
* `EfronStein.lean`: `efron_stein`.

Added 12-31 (fourth session; see CI for the last green commit):
* `LocalErrors.lean`: joining routes; `LocErr`; statement (1.2) (`T_le_of_locErr`); the random local
  error with exponential tail at a disc of radius `ρ` (`exists_err`); the local error `e(q)` for all
  ends of roads at a cell (`exists_roadErr`).
* `Event.lean`: the event `N_a(x)` (`Full`, `Joined`, `Nev`), locality (`nev_iff_of_agree`,
  `adj_local`), measurability, `exists_nev_bound`.
* `Blocked.lean`: truncated segment costs `locCost`, locality, measurability, independence of far
  segments (`indepFun_locCost`).
* `LittleO.lean`: `exists_excess_bound` (replaces the subadditive ergodic theorem).
* `QLittle.lean`: `exists_mu_qdev` (`T_n/n → μ` in mean, `q(n) = o(n)`), `exists_mu_Rq`
  (`R(t) = o(t)`).

All of it is green on CI (commit of run 52976857317).

For (2.1): use `exists_locErr_bound` for the small rectangles at the end of the halving and
`ExpBound.sup` for the maxima; `qdev` bounds the single segments after `map_T_eq`.

Added 12-31 (fifth session, `Ch2/`; all green on CI, run 52996674259, commit a8d0a1763a):
* `Sweep.lean` (`cst`, `exists_sweep`), `Short.lean` (`Setting`, `Qs`, statement (2.1)
  `exists_short`, `exists_dist_bound`).
* `First.lean` `exists_first_bound`: first bound of Lemma 2.1, uniformly over two rectangles
  (half sides `s/256` along, `C0 W_s` across), for points whose nearest set is a singleton.
* `Indep.lean` (`lintegral_prod_classes`), `Upper.lean` (statement (2.3) `exists_upper`).
* `Pieces.lean` (`SrcSet`, `Dc`, `Xp`, `sub_route`, `decompose`), `Lower.lean` (statement (2.2)
  `exists_lower`, `exists_hole`, `tsum_pi_prod`).
* `Every.lean` `exists_every`: every exponent, for one segment with `κ L <= l <= M L`.
  (The uniform version over two intervals with every exponent is NOT proved; the plan below does
  not need it beyond finitely many places.)
* `Tube.lean` `exists_tube`: Lemma 2.2 for two given places within `W` of the two centres
  (`split_route`, `norm_ge_add`).
* `Nondeg.lean` `setting_Rq` (the setting holds with `A = R(L)` at every `L >= 1`),
  `exists_nondegenerate`: at large records `P(|T_L/mu - L| > R(L)/4) >= p`.

### Added 12-31, sixth session (`Ch2/`)

* `Extend.lean`: `exists_setting_extend` (the setting at scale `M L` with `A' = K M^α A`; this is how
  lengths above `L` are reached), `exists_ball_bound` (first bound on two balls of radius `2 W_s`),
  `expBound_of_lintegral`.
* `Tube.lean`: `exists_tube` is now uniform: one event for all `z, z'` within `W` of the centres
  (with `nearest` a singleton).
* `Move.lean`: `exists_move`, the modulus estimate which replaces Lemma 3.1. For every `ε, γ` there
  is `δ`: moving the near end by `|a| ≤ D A` along and `δ W` across changes the cost by
  `(a1 - a0)` up to `ε A`, except with probability `γ`, uniformly (`A = R(L)`, `W = √(L A)`,
  length `σ ∈ [L, 2L]`). The far end is moved by reversing the frame.
* `Boxes.lean`: `exists_box_lower`, the second half of Lemma 2.1: for all `u, v` in balls of radius
  `D √(L A)` at distance in `[L, 2L]`, `(|u-v| - cost)⁺ / A` has every exponential moment.

* `Above.lean`: `exists_above_box`, step 1 of the plan below for Lemma 3.2 (done).

All of the above is green on CI (run 53005136318, commit 1d514dc4a4). NEXT: step 2 below.

### Added 12-31, seventh session (`Ch2/`): Lemma 3.2, by a shorter route than the old plan

No independent blocks are used. Suppose `P(cost(0, L) <= L + A/8) <= p`.

* `Uniform.lean` `exists_uniform`: every pair of vertices in neighbouring columns of a long box
  gains `A/16` over its distance, outside a rare event (`exists_move` on grid frames).
* `Coarse.lean` `exists_coarse`: cutting a route at the columns, length `k L` gains `k A / 32`.
* `Variance.lean` `exists_often_below`: copy of `exists_lower` with step `k L`; with `E T_s / s -> 1`
  this gives `P(cost_L <= L + A/8) > p`.
* `AtRecords.lean` `exists_variance`: **Lemma 3.2**, `Var T_L >= c R(L)^2` at large records
  with `R(L) <= eta L`.
* `Strips.lean`: `isPoisson_strips`, `variance_le_strips` (Efron-Stein, drawing one strip anew),
  `lintegral_sq_update` (only the increase counts, twice).
* `Prop33.lean`: `def VarUpper` (**open**: the upper bound of the variance at records) and
  `exists_ratio_of_varUpper` (**Proposition 3.3** from it). Green, run 53022929185.

### Added 12-31, eighth session (`Ch2/`): Proposition 3.3 without conditions, and §4

All green on CI (run 53063322638, commit 67b43d8778), no `sorry`.

* `Lower.lean` `exists_lower_paths`: as `exists_lower`, keeping the cells of the shortest route.
* `VarUpper.lean` `exists_var_upper`: `Var tau_L <= C (L/s) log(2L/s)^2 R(s)^2` for `L <= B s`,
  `C` independent of `B`. No records needed. Also `qdev_congr`, `Setting.congr`.
* `Prop33.lean` `exists_ratio`: **Proposition 3.3**, and `q(n)/n -> 0` for the same `mu`.
* `Shape.lean` `exists_many_steps` (gives `mu`, the ratio bound, an exponential moment of `k`
  steps), `exists_deviation` (**Lemma 4.1**), `exists_shape` (**Lemma 4.2**, item 1, all pairs of
  vertices). Later lemmas should take `mu` and the ratio bound from `exists_many_steps`.
* `ShapeCut.lean` `exists_shape_cut` (**Lemma 4.2**, item 2, all points of `M_N`, `N >= r/C1`,
  error `r^(24/25)`); also `exists_near_segment`, `re_mem_of_ellipse`, `walk_of_route`.

Tips: `π` is `Real.pi` under `open Real`. Keep large `set` numbers (`m + 600`) behind
`clear_value`. A CI round takes 20 to 45 minutes.

### Added 12-31, ninth session (`Ch2/`): §§5-6 (check CI; new files were pushed unbuilt)

* `PlanarWalk.lean`, `Scales.lean`, `Lemma51.lean` `exists_directions`: **Lemma 5.1** for the cut map.
* `CrossTools.lean`, `Cross.lean`, `Cor52.lean` `exists_mean_cross`: **Corollary 5.2**.
* `UniformLow.lean`, `BelowTools.lean`, `Below.lean` `exists_below`: the lower deviation of
  **Lemma 3.2**, `P(cost_L <= L - c R(L)) >= p` at large records. Not proved before (only the
  variance); §6 and chapters 3, 4 need it.
* `FreeDirs.lean` `exists_free_dirs`: Lemma 5.1 for shortest free routes (`Shortest`).
* `Crossing.lean` `exists_fast`: **Lemma 6.1**, in every place and direction (`Fast`, `rect`).
* `TubeSlack.lean` `exists_tube_slack`: Lemma 2.2 with excess `mu Q`, through one vertex.
* `FaceWalk.lean` (`walk_vertices`, `face_walk`, `walk_core`), `FaceMoment.lean`
  (`exists_face_moment`), `Flat.lean` `exists_flat`: **Lemma 6.2** (fourth moment, often below at
  records, walks within one of the cheapest stay in `|x2| <= H W` up to `C exp(-c H^2) + o(1)`).

### Chapter 3, pieces (`Ch3/`)

§§5-6 of chapter 2 and the first three files here are green with the axiom check of the whole
package (CI run 53202917655, commit 6e04bb3a08).

* `NoThree.lean` `no_three`: the planar fact of Lemma 1.1 (three disjoint ways between two places
  do not exist), by turnings at one end; no `K_(3,3)`.
* `Bands.lean`: costs computed after redrawing the points outside a horizontal band; for disjoint
  bands they are uncorrelated.
* `UpperExact.lean` `upper_of_variance`: Theorem 5.1 (`q(n) <= C n^(1/3)`) from the bound
  `E (F(0) - F(b))^2 <= C (b + 1)` (Corollary 4.2).
* `FromContacts.lean` `variance_of_contacts`: Corollary 4.2 from the bound
  `contactInt <= C (sa L)^k` (Proposition 4.1, still open), by Proposition 8.1 of chapter 1.
* `Near.lean`: (1.1) `cheap_near`, (1.2) `contact_low`, `contact_delays`.
* `Trace.lean`: a walk can be cut at any point it passes through (`walk_through`); prefixes, tails,
  `meet_close`.
* `Apart.lean`: metric part of Lemma 1.1: prefixes of different types are disjoint (`types_apart`),
  and a route of one contact near another forces the places together (`prefix_disc`, `tail_disc`).
* `Separate.lean` `no_three_discs`: planar part of Lemma 1.1: no three disjoint walks between the
  circles around two places, each with its own way to infinity.
* `Truncate.lean` `no_two_places`, `Lemma11.lean` `routes_false`, `Lemma11Contacts.lean`
  `contacts_close`: **Lemma 1.1** for contacts (green in run 53258637183).
* Green in run 53258637183: `Linear.lean` (2.7), `Recursion.lean` (the iteration of (4.1)),
  `Classes.lean` (the independence count of Lemma 3.3).
* `Count.lean` (number of contacts with values in an interval), `Reach.lean` (contacts lie near
  the source), `Bounded.lean` (`contactInt_bounded`, statement (1.3)), `Face.lean` and
  `LeftFace.lean` (the two face cases of Proposition 4.1): green in run 53268009081 except
  `Bounded.lean` (fixed after it).
* `Refill.lean` (the change of a region), `Parity.lean` and `Sides.lean` (`no_passage`: the
  "which sign" claim of Proposition 2.1, by turning angles), `Ch4/Spread.lean` (`spread`: the
  anticoncentration used in Theorem 7.1, without Berry-Esseen): check CI.
* Run 53276148749: every `Ch3/` file is green (also `LeftProb.lean`); only `Ch4/Spread.lean`
  failed (the name `π`), fixed after it.
* Open in chapter 3: the rest of §2 (the change), §3 (Lemmas 3.1, 3.2), the assembly of
  Proposition 4.1, Corollary 5.2.

### Chapter 4, pieces (`Ch4/`)

* `Spread.lean`, `Chain.lean`: the anticoncentration which ends Theorem 7.1 (`Ch4.spread`,
  `Ch4.not_chain`), without Berry-Esseen.
* `Butterfly.lean`: Reimer's butterfly theorem (`Ch4.butterfly`), by linear algebra.
* `Reimer.lean`: `2^n |A box B| <= |A| |B|` on the cube (`Ch4.reimer`).
* `ReimerProduct.lean`, `ReimerMeasure.lean`: the same for finite products (`Ch4.reimer_pi`) and for
  events of finitely many types in a product measure (`Ch4.reimer_types`), as needed in Lemma 5.2.
  Check CI for these four.

### Next

Done already: **Corollary 7.2** is `many_records` (`Ch2/Records.lean`), taking the bound of
Proposition 7.1 and the growth of Proposition 3.3 as arguments. `Ch2/Directions.lean` has the plane
geometry of Lemma 5.1 (stable directions, direction of the end, the cone of item 2).

Proposition 7.1 and Corollary 7.2 are done (`Ch2/Prop71.lean`). After §§5-7: chapters 3 and 4.

## Open

`OpenBounds` in `Solution.lean`: `LengthBounds` and `WanderingOrder` between the nearest points,
`LengthOrder` and `WanderingOrder` with the two points added. This is the content of chapters 1 to 4
of the written proof. No theorem may be assumed instead.

## Next steps

1. Chapters 2 to 4. The parity argument of chapter 3 uses `Winding`, with a formula for the jump
   across an edge.
2. The two points added at 0 and r: from the nearest points, by fences; no second linear bound.
3. `formalization.yaml`, the statement in the form of `Challenge`, and a current comparator file
   (the present one names a theorem which is not declared).

### Added 12-31 (`Ch2/Prop71*.lean`): Proposition 7.1 and Corollary 7.2

**Proved.** All files compile with no `sorry` (CI runs 53161800402 and 53161808185, commit
a49ca310af; those runs failed only in files of §§5-6, so the axiom check of the whole package has
not run on them yet). The route differs from
the paper and needs no conditioned linear bound and no planarity: a covariance estimate against
centred "highway" indicators redrawn in a thin corridor.

* `Prop71Junction.lean` short junctions, `Prop71Chain.lean` long chains are rare,
  `Prop71Cut.lean` routes which use a highway (`Site.through`), `Prop71Var.lean` redrawing and
  orthogonality, `Prop71Site.lean` highway and good events, `Prop71Path.lean` cutting a route and
  walks through rare squares, `Prop71Local.lean` bad places are rare.
* `Prop71.lean`: `P71.exists_qdev_lower` (**Proposition 7.1**: `c n^(1/20) <= q(n)`, with the same
  `mu` as `q(n)/n -> 0` and the ratio bound), `P71.exists_many_records` (**Corollary 7.2**).

CI run 53202917655 (commit 6e04bb3a08) is the first green run of the whole package with these
files, including the axiom check of every module. Then added to `Ch2/Prop71.lean`:
`P71.exists_record_facts`, Proposition 3(c) of the paper (`proximity-routes.tex`) for one `mu`:
`(t/s)^(1/100) <= R(t)/R(s) <= C (t/s)^(7/10)`, `c n^(1/20) <= q(n)`, and the records of
Corollary 7.2. `exists_many_records` now also gives `q(n)/n -> 0`, which fixes its `mu`.

### Added points (`AddedPoints.lean`, compiles, same CI runs)

`Added.exists_added_bound`: adding the points `0` and `r` changes the length of a shortest route by
a bounded amount in `L^2`, uniformly in `r` (two fences of Lemma 4.1, no second linear bound, no
general position after adding points). `Added.lengthOrder_added`: `LengthBounds` for the nearest
points gives `LengthOrder` with the two points added. `Added.measurable_added`: measurability.
`Added.openBounds_of_nearest`: `LengthBounds` and `WanderingNear` for the nearest points give
`OpenBounds`.

**Target for chapter 4 (wandering):** prove `Added.WanderingNear P E ω` (all routes
between the nearest points which are at most a constant `L` longer than a shortest one). Then
`Added.wanderingOrder_nearest` and `Added.wanderingOrder_added` give both `WanderingOrder` fields
of `OpenBounds`; `Added.lengthOrder_added` gives its third field from `LengthBounds`
All of `AddedPoints.lean` and
`Ch2/Prop71*.lean` compiles (CI run 53191260757, commit b200b3846b).
