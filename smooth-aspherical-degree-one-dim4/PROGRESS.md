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

* `Geometry/Compat.lean`: compatible tubes of all simplices (`lem:tubes` (1), (2), `dg ∘ σ = 0`), by induction
  down on the simplex; projections of tubes; the mirrors may be moved out by a small `δ` (`exists_tubes`).
* `Geometry/TubeSystem.lean`: `TubeSystem` with all properties (1)-(4) (`exists_tubeSystem`).
* `Geometry/Circles.lean`: `split`, `far` (equation (far)), the circle actions `rot`.
* `Geometry/Level.lean`: `τ`, `Θ`, the flow. `Geometry/Regular.lean`: `Θ` is a regular level set transverse
  to the mirrors. `Geometry/Flow.lean`: the flow is a flow, smooth, keeps `Θ`, mirrors, small `g`.
* `Geometry/Dir.lean`, `Geometry/Height.lean`: `lem:h` (the map `h`, smooth, `h (flow s p) = h p + s`).

* `Geometry/WLevel.lean`: at a point of `Θ ∩ P`, the sum of the `τ`, a smooth lift of `h` and the
  mirrors there have independent differentials (`W` is cut out transversely).
* `Geometry/Beta.lean`: `W = h⁻¹(0) ⊂ Θ`, and `flow 1` maps `W` bijectively to itself.
* `Geometry/Graph.lean`: the analytic core of `lem:graph` (`exists_unique_graph`: exactly one `(θ, m)`
  with `Στ = 1` and angle sum `0`, uniformly in the simplex).

* `Geometry/GraphL.lean`: `exists_unique_over`, the same for the planes of `L` over a point of `L_#`.
* `Geometry/GraphSmooth.lean`: `contDiffAt_graph`, the point depends smoothly on the data.

* `Geometry/Place.lean`: `exists_place`: an open `O ⊇ L_#` (`Lsh`) and a smooth `z` on `O` with
  `(a, z a) ∈ W`, off all mirrors (`gfun > β/2`), cone condition `4 |im w| < -re w`, and the vertices with
  `τ ≠ 0` over a point of `L_#` are in its simplex.  So `lambda : O -> W` is done.

* `Smooth/Local.lean`: slice charts of sets that are locally regular zero sets; tangent vectors of the slice.
* `Geometry/Manifold.lean`: `exists_manifold`: the smooth 4-manifold `W⁺ ⊇ W₀ = {g ≥ 0, Στ = 1, h = 0}`,
  `W₀` compact, the `g` of the faces a regular family on `W⁺` (`Smooth/Reflected.lean` applies).
* `Geometry/Embed.lean`: `exists_embedding`: `lambda` is a smooth open embedding of `O` into `W⁺`.
* `Geometry/Setup.lean`: `exists_setup`: all constants at once for the complex `L`.
* `Geometry/Cocycle.lean`: the cocycle `n` on `L` (`nL`, zero on `L₁`), by `decide +kernel` in blocks of
  10 squares.  One block for all of `L` ran the CI machine out of memory; keep the `seal` of the lists.
* `Geometry/Phi.lean`: `phi : Θ -> XX D.graph univ`, the map to the space of tori (no Salvetti complex).
* `Geometry/Incl.lean`, `Geometry/InclL.lean`: `lem:incl` (`exists_incl`): `J` is the formula `bary`, and
  `phi ∘ lambda ∘ J` is homotopic to the inclusion of `L₁` into the space of tori of `L`.

CI: library run green at c273b7deaf (run 53270553709), no `sorry`.

## Asphericity of `L` and `lem:Y` (check CI; first complete run pending)

`L` is shown aspherical by a history of its graph (1360 vertices): remove dominated vertices and edges,
and three times cut along a circle, down to a 25-cycle.  The group is the iterated HNN extension
`<z,b,x,s | b z b^-1 = z^2, x z^-1 x^-1 = b, s (z x) s^-1 = z>`.  Every edge carries a word of at most
four letters; every triangle multiplies to 1 or to a relator.
* `Geometry/Collapse.lean`: universality goes back along removals of dominated vertices and edges.
* `Aspherical/CutStep.lean`: one cut whose wall is a circle gives the HNN extension (`cut_step`).
* `Aspherical/Timed.lean`, `TimedCut.lean`: Boolean conditions on a history and their soundness.
* `Geometry/LData.lean` (generated data), `LAsph.lean` (all checks, `universal`), `LPoints.lean`,
  `LIso.lean` (the history is the graph of `D.graph` on `VertL`; `exists_voltage`).
* `Geometry/LTorus.lean`: `exists_torus`: `XX D.graph univ` is aspherical (`lem:Y`).

Next: `lem:Theta`: the pullback of the covering of `XX` along `phi` is simply connected and acyclic
(paper: `lem:compl` in each plane, then the union over the vertices).  Then `lem:torus`, `lem:U`, `lem:V`,
the exchange, Davis, the degree argument.  Also still needed for `Voltage.IsSub`: `L_1` with `A`.

## Open: `OpenDim4` (a `Witness 4`)
DESIGN.md "from scratch" items 2-9, and:
* `Reflected F ≃ₜ {u^2 = g}` (Davis' files use the collared `Reflected`). Route: flows of a vector field
  `V` with `dg_1 V = 1`, `dg_k V = 0` near the corner, one mirror at a time (topological collars suffice).
  Needs continuous local flows on a compact piece of a manifold.
* the conical structure on the neighbourhood `O`: take the core to be a smooth compact neighbourhood `N`
  of the polyhedron (`{F >= 1/2}`), `ρ` the collar coordinate (`Smooth/Collar.lean`). Then the flip is smooth.
