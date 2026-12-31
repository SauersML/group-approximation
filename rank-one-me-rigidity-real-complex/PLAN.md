# Plan

## Route
Paper: research/even-rank-one-lattices-are-measure-equivalence-rigid-proof.md (commit a5f86fa2e7),
with research/quaternionic-lattices-are-measure-equivalence-rigid-proof.md (Lemmas 1-4).

Reused (copied from `hyperbolic-lattice-couplings`, namespace renamed): `Taut/`, `Algebra/`,
`Kazhdan/`: model of hyperbolic space, barycentre, boundary maps (Lemma 1), Jacobian bounds
(Lemmas 2, 3), degree (Lemma 4), lattice examples, orientation, couplings and the Bader-Furman-
Sauer reduction.

New, in `RankOneMERigidity/Reduction/`:
* `Isometries.lean`: isometries from nonzero degrees of both natural maps (no integrability).
* `Orientation.lean`: orientation preserving cocompact lattice over any scalars.
* `Degree.lean`: the open statement `NaturalDegreeNeZero`.
* `Rigidity.lean`: rigidity and tautness from it.
* `../Bridge.lean`, `../Solution.lean`: to the Challenge definitions.

Step 5 of the paper (Euler characteristic) is not needed: with d != 0 and d' != 0 the two volume
inequalities already give equality.

## Lemma tree for the open statement (nothing of it is formalized yet)
1. Middle L2 harmonic forms on the ball. Shortcut: in real dimension 2k the Hodge star on k-forms
   is conformally invariant, so in the ball model they are the closed and coclosed k-forms in L2 of
   the Euclidean ball; constant forms show they are nonzero. No representation theory is needed for
   nonvanishing. Vanishing in other degrees is only used for Step 5, which is skipped.
2. Pullback T(f,a) = f F^* a is square integrable (bounded minors of order k, have it).
3. d = 0 implies the closed span W of projected pullbacks is isotropic (area formula, have it in
   `Taut/Area`; Stokes on L2 forms, missing).
4. von Neumann dimension of closed submodules of sums of L2(M), M = L^oo(Y) x Gamma:
   faithful, subadditive, continuity under cutoffs. Missing in Mathlib and in the repository.
5. L2 de Rham theorem (Dodziuk 1977) for a cocompact triangulated manifold, integration on
   simplices. Missing. This is a published theorem the paper cites; it could be taken as a
   hypothesis of a separate conditional theorem once stated in Lean.
6. Invariant triangulation of hyperbolic space. Partly in `Taut/Simplex`.
7. Measurable chain maps psi, phi, homotopies, cutoff estimate (ii)-(iv): pure measure theory and
   linear algebra over 4.

## What Mathlib lacks
L2 de Rham / Hodge theory, smooth forms on the ball beyond `extDeriv`, von Neumann dimension,
triangulations of manifolds.

## Outside libraries looked at (30 December 2026)
constantterm/gln at 9924a353 (Apache-2.0) and scottnarmstrong/DeGiorgi at 4c1b3077 (Apache-2.0):
by file names, neither has L2 cohomology, Hodge theory or von Neumann dimension. DeGiorgi is
scalar elliptic regularity. Nothing was taken from either.
