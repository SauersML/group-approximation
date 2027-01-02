# Progress

Resume from `DESIGN.md`. Push with `[library smooth-aspherical-degree-one-dim4]`. Never build on the Mac.
CI: the step "Show the errors of all files at once" lists the errors of every file.

## Done (check CI for the latest green commit)
* Package skeleton; the Lean files of `aspherical-hopf-question` copied (namespace `SmoothAsphericalDimFour`).
* `Challenge.lean`: `Statement` (turn into `theorem ... := by sorry` plus Solution at build-only time).
* `Smooth/Submanifold.lean`: submanifolds from slice charts.
* `Smooth/LevelSet.lean`: regular zero sets are submanifolds.
* `Smooth/Reflected.lean`: `{(x,u) | u_j^2 = g_j x}` is a smooth manifold, compact if `{g >= 0}` is.
* `Smooth/Glue.lean`: a space covered by open copies of manifolds with smooth changes is a manifold.
* `Smooth/Exchange.lean`: the exchange (`IsConical.Exchange`) is smooth if both embeddings and the flip are.
* `Smooth/Collar.lean`: collar coordinates of a compact regular level set.
* `Smooth/Product.lean`, `CircleTopClass.lean`: dimension raising by circles.
* `Reduction.lean`: `statement_of_open : OpenDim4 -> (statement for every n >= 4)`.
* `Geometry/Planes.lean`: `lem:planes` (the planes of the squared lattice, all simplices).
* `Geometry/Faces.lean`, `Geometry/Cut.lean`: `lem:faces`, `lem:cut` (cutting off all faces).
* `Geometry/Barycentric.lean`: the subdivision embeds (injectivity in `lem:Lsharp`).
* `Geometry/Move.lean`: `lem:move` by Euler steps, no flows.
* `Geometry/Thicken.lean`: the smooth neighbourhood of a cubical complex, no critical points.

* `Geometry/Polytope.lean`: a compact `{l_j <= 1}` is the hull of its vertices; its faces are `Faces`.
* `Geometry/PlanePolytope.lean`: `PlaneData`, the polytope `P1`, property (B), `lem:faces`, statement (F)
  (`eventually_point_of_chain`, `eventually_chain_on_planes`, `surjective_chain_planes`).
* `Geometry/LatticePlanes.lean`: `lem:planes` for every simplex, and `PlaneData` of a flag subcomplex.
* `Geometry/Squared.lean`: any set of unit squares cut from the centres is flag and has `PlaneData`.
* `Geometry/Lsharp.lean`: `lem:Lsharp` (a), and `PlaneData` of the complex `L` (`exists_planeData_L`).
  (Check CI for which of these are green.)

* `Geometry/Bump.lean`: the bump `psi` and the one point of a ray where the `tau` add up to `1`.

* `Geometry/Sections.lean`: smooth right inverses with prescribed values (induction step of `lem:tubes`).
* `Geometry/Tubes.lean`: for each simplex, the directions of its tube, killed by `dg` near the mirrors.
* `Geometry/TubeMap.lean`: the tube `e + sigma(e) z` is a diffeomorphism near a compact piece of the plane.

Next: compatibility (2) of `lem:tubes` by induction down on the size of the simplex, feeding
`exists_smooth_rightInverse` with the prescriptions `sigma_T (pi_T x)` on the tubes of larger simplices
(`exists_tube` gives `pi_T`); then (4) by compactness, the circle actions, `Theta`.  Also open: `lem:compl`,
`lem:Y`, `lem:torus`, `lem:h`, the flow, `lem:graph`, `lem:incl`, `lem:U`, `lem:V`, the exchange and Davis.

## Open: `OpenDim4` (a `Witness 4`)
DESIGN.md "from scratch" items 2-9, and:
* `Reflected F ≃ₜ {u^2 = g}` (Davis' files use the collared `Reflected`). Route: flows of a vector field
  `V` with `dg_1 V = 1`, `dg_k V = 0` near the corner, one mirror at a time (topological collars suffice).
  Needs continuous local flows on a compact piece of a manifold.
* the conical structure on the neighbourhood `O`: take the core to be a smooth compact neighbourhood `N`
  of the polyhedron (`{F >= 1/2}`), `ρ` the collar coordinate (`Smooth/Collar.lean`). Then the flip is smooth.
