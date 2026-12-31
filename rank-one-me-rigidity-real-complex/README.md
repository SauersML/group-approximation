# Lattices in SO(2k,1) and SU(k,1), k >= 3, under measure equivalence, without integrability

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

## The Lean proof

* **Main theorems.** `RankOneMERigidity.measureEquivalent_real_lattice`,
  `RankOneMERigidity.measureEquivalent_complex_lattice`,
  `RankOneMERigidity.isTaut_real_isomGroup`, `RankOneMERigidity.isTaut_complex_isomGroup`
  (`RankOneMERigidity/Solution.lean`).

The route. The natural map of an ergodic self-coupling has nonzero degree (in both directions, so
the Euler characteristic step of the paper proof is not needed). The degree is computed from the
density of pullbacks (`pullbackDensity`, `Pullback/Final.lean`): every smooth closed square
integrable form of middle degree on the coupling side is an `L^2` limit of sums of pullbacks
`f F^*c` and of exact forms. Its proof counts von Neumann dimension in `l^2` of the Rips complexes,
compares the cochains of the two lattices through chain maps of the natural maps (`Pullback/`), and
passes to forms through Whitney forms of integrals over iterated cones (`Whitney/`). Then an
unfolding over the group, Stokes' theorem against `C^1` pullbacks, and two explicit forms on the
ball that do not pair to zero.

The von Neumann algebra hull and dimension chase in `Dimension/` are ported from constantterm/gln,
commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0; the final proof does not use them.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
