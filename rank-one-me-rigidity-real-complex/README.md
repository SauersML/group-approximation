# Lattices in SO(2k,1) and SU(k,1), k >= 3, under measure equivalence, without integrability

**Unfinished: one step is not proved.** The four statements are verified in Lean only under the
hypothesis `PullbackDensity`.

## Statements (`RankOneMERigidity/Challenge.lean`)

Let `G` be the full isometry group of real hyperbolic space of even dimension at least 6, or of
complex hyperbolic space of complex dimension at least 3. Every countable group that is measure
equivalent to a lattice in `G` has a homomorphism to `G` with finite kernel whose image is a
lattice, and `G` is taut. Nothing is assumed on integrability.

R. J. Zimmer (1980) asked about rigidity in rank one. U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193, Invent. Math. 194 (2013)) treated real hyperbolic spaces under integrability and
left the complex ones open. The paper proof is
`research/even-rank-one-lattices-are-measure-equivalence-rigid-proof.md` in
SauersML/group-approximation (commit a5f86fa2e7). It has had AI review only.

## State of the Lean proof

* **Main theorems.** `RankOneMERigidity.measureEquivalent_real_lattice_of`,
  `RankOneMERigidity.measureEquivalent_complex_lattice_of`,
  `RankOneMERigidity.isTaut_real_isomGroup_of`, `RankOneMERigidity.isTaut_complex_isomGroup_of`
  (`RankOneMERigidity/Solution.lean`). Each gives a statement of the Challenge from a
  hypothesis on density of pullbacks.

The hypothesis is `PullbackDensity` (`RankOneMERigidity/Reduction/Degree.lean`): for the natural
maps of an ergodic self-coupling, every smooth closed square integrable form of middle degree on
the coupling side is an `L^2` limit of sums of pullbacks `f F^*c` and of exact forms. This is the
conclusion of Step 4 of the paper proof, where it follows from von Neumann dimension theory and the
`L^2` de Rham theorem. It is the paper's own step, not a theorem of the literature, and it is not
proved here. No von Neumann algebra, Hodge theory or cohomology occurs in its statement.

Everything else is proved, including that the degree of the natural map is not zero if the
hypothesis holds: an unfolding over the group, Stokes' theorem against `C^1` pullbacks, and two
explicit forms on the ball that do not pair to zero. Against the paper: the degree is shown nonzero
in both directions, so Step 5 (the Euler characteristic) is not needed.

Toward `PullbackDensity`, proved in Lean but not yet connected to it: square integrable closed
forms are Whitney forms of their integrals over iterated cones up to exact forms (`Whitney/`);
the dimension chase (`Dimension/`, the von Neumann algebra hull ported from
constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0); the crossed
product of a coupling; homotopies of chain maps (`Chains/`). Missing: the cochain spaces of the
coupling as modules over that algebra, the two chain maps between them as matrices, and the
assembly. See `PROGRESS.md`.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
