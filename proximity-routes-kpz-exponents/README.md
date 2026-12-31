# Shortest routes in planar proximity networks (unfinished)

David Aldous asks for the orders of magnitude of the length fluctuations and of the wandering of
shortest routes in proximity graphs on a Poisson process in the plane
(<https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html>). C. Hirsch,
D. Neuhäuser and V. Schmidt (ESAIM Probab. Stat. 20 (2016)) conjectured the exponent 1/3 for the
length on the Delaunay triangulation. The statement formalized here: for the Gabriel graph, the
relative neighbourhood graph, the beta-skeletons with `1 <= beta <= 2` and the Delaunay
triangulation, the length has standard deviation of order `r^(1/3)` and the route strays by order
`r^(2/3)`.

**The Lean proof is not finished.** The statement is `KPZStatement` in
`ProximityRoutesKPZ/Challenge.lean`. The written proof is in the repository
SauersML/group-approximation, page
`research/shortest-routes-in-proximity-networks-have-kpz-proof.md`; it was found and written by AI
agents, directed by Sauers, and no human expert has checked it. See `PLAN.md` and `PROGRESS.md`.

* **Main theorems.** Proved: `ProximityRoutesKPZ.exists_poissonProcess`,
  `ProximityRoutesKPZ.IsPoissonProcess.campbell`, `ProximityRoutesKPZ.IsPoissonProcess.ae_noChain`,
  `ProximityRoutesKPZ.IsPoissonProcess.ae_exists_shortest`,
  `ProximityRoutesKPZ.SmallBall.small_ball_sum`,
  `ProximityRoutesKPZ.IsPoissonProcess.indepFun_counts`, `ProximityRoutesKPZ.delaunay_edges_disjoint`,
  `ProximityRoutesKPZ.IsPoissonProcess.ae_generalPosition`,
  `ProximityRoutesKPZ.Cut.exists_connections`,
  `ProximityRoutesKPZ.Linear.exists_linear_route`, `ProximityRoutesKPZ.Linear.exists_linear_bound`,
  `ProximityRoutesKPZ.Linear.exists_moment_bound`, `ProximityRoutesKPZ.Meas.measurable_routeDist`,
  `ProximityRoutesKPZ.Grid.exists_finset_grown`, `ProximityRoutesKPZ.Grid.connected_boundary`,
  `ProximityRoutesKPZ.Grid.measure_le_cluster`, `ProximityRoutesKPZ.Forest.exists_useful_path`, `ProximityRoutesKPZ.empty_disc_template`,
  `ProximityRoutesKPZ.empty_disc_delaunay`, `ProximityRoutesKPZ.Fast.exists_mu`,
  `ProximityRoutesKPZ.Winding.route_meets`, `ProximityRoutesKPZ.kpz_of_openBounds` (a reduction:
  its hypothesis OpenBounds is not proved).
  Not proved: the statement KPZStatement.
