# Design

## Statements
Four theorems in `Challenge.lean`: rigidity under measure equivalence and tautness, for the isometry
groups of quaternionic hyperbolic space (dimension at least 2) and of the Cayley hyperbolic plane.
No hypothesis beyond the lattice and the coupling. Existence of cocompact lattices and property (T),
which the proof needs, are proved inside the package.

## Ported
* Library files from the package `hyperbolic-lattice-couplings` (Lean 4.37), namespace renamed:
  quaternionic case complete, and the Cayley plane up to `Taut/Kazhdan/PlaneMain.lean`.
* From `SauersML/group-approximation` main (Lean 4.32): `Taut/Lattice/Tensor.lean`,
  `Taut/Plane/Hermitian.lean`, `Taut/Plane/Lattice.lean` (existence of a torsion-free cocompact
  lattice of the Cayley plane), `Taut/Frame/PlaneFinal.lean` (the theorems without premises).

## New
`Defs.lean` / `Challenge.lean` (octonions, Mostow's distance on the ball of O^2, its isometry group),
`Bridge.lean` (the ball with that distance is isometric to the chart model; transfer along an
isomorphism of topological groups), `Solution.lean`.

## Conditional results on main
Theorems of `Taut/Frame/PlaneMain.lean` take a lattice of the plane and its property (T) as premises.
Both are discharged in `Kazhdan/PlaneMain.lean` and `Plane/Lattice.lean`. Nothing is left to assume.
