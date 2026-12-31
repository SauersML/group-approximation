# Lattices in SO(2k,1) and SU(k,1), k >= 3, under measure equivalence, without integrability

**Unfinished: one step is not proved.** The four statements are verified in Lean only under the
hypothesis `OpenDegreeStep`.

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
  (`RankOneMERigidity/Solution.lean`). Each gives a statement of the Challenge from the
  hypothesis `OpenDegreeStep`.

`OpenDegreeStep` (`RankOneMERigidity/Reduction/Degree.lean`) says: for an ergodic self-coupling of
a cocompact lattice, in even real dimension at least 6, the degree of a natural map is not zero. It
is Steps 1-4 of the paper proof. It is the paper's own argument, not a theorem of the literature,
and it is the mathematical core of the result. Everything else is proved: a lattice that preserves
the orientation, boundary maps, natural maps and degrees, the volume argument, and the reduction of
Bader, Furman and Sauer to all measure equivalent groups.

One change against the paper: the degree is shown nonzero in both directions, so the volume
argument gives equal covolumes, and Step 5's Euler characteristic count is not needed.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
