# Lattices in SO(2k,1) and SU(k,1), k >= 3, under measure equivalence, without integrability

**Unfinished: one `sorry` remains in the proof.** The statements are not yet verified in Lean.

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

Proved: everything except the statement `naturalDegreeNeZero`
(`RankOneMERigidity/Reduction/Degree.lean`): for an ergodic self-coupling of a cocompact lattice,
in even real dimension at least 6, the degree of a natural map is not zero. This is Steps 1-4 of
the paper proof (L2 harmonic forms and a comparison with simplicial cochains). It is the
mathematical core of the result. It is the paper's own argument, not a theorem of the literature.

From that statement, Lean code proves the four theorems: a lattice that preserves the orientation,
boundary maps, natural maps and their degrees, the volume argument, and the reduction of Bader,
Furman and Sauer to all measure equivalent groups. Most of this code is that of the package
`hyperbolic-lattice-couplings`.

One change against the paper: the degree is shown nonzero in both directions, so the volume
argument gives equal covolumes, and Step 5's Euler characteristic count is not needed.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
