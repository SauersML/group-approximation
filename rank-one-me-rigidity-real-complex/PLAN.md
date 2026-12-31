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
* `Degree.lean`: the open statement `PullbackDensity`; nonzero degrees from it.
* `Rigidity.lean`: rigidity and tautness.
* `../Bridge.lean`, `../Solution.lean`: to the Challenge definitions.

New, in `RankOneMERigidity/Density/`: the proof that dense pullbacks force a nonzero degree
(`Wedge`, `Stokes`, `Unfold`, `Degree`, `Test`).

Step 5 of the paper (Euler characteristic) is not needed: with d != 0 and d' != 0 the two volume
inequalities already give equality.

## Lemma tree
1. Middle forms on the ball that do not pair to zero. Done (`Density/Test.lean`), by pullbacks of
   constant forms; no representation theory and no harmonic forms.
2. Pullbacks f F^*c are square integrable. Done.
3. d = 0 implies the pullbacks pair to zero; exact forms pair to zero with closed ones. Done.
4. von Neumann dimension of closed submodules of sums of L2(M), M = L^oo(Y) x Gamma:
   faithful, subadditive, continuity under cutoffs. Missing.
5. L2 de Rham theorem (Dodziuk 1977) for a cocompact triangulated manifold. Missing.
6. Invariant triangulation of hyperbolic space. Partly in `Taut/Simplex`.
7. Measurable chain maps, homotopies, cutoff estimate (ii)-(iv): measure theory and linear algebra.
Items 4-7 prove `PullbackDensity`.

## What Mathlib lacks
L2 de Rham / Hodge theory, von Neumann dimension, triangulations of manifolds.

## Outside libraries looked at (30 December 2026)
constantterm/gln at 9924a353 (Apache-2.0) and scottnarmstrong/DeGiorgi at 4c1b3077 (Apache-2.0):
by file names, neither has L2 cohomology, Hodge theory or von Neumann dimension. DeGiorgi is
scalar elliptic regularity. Nothing was taken from either.
