# Measure equivalence rigidity in quaternionic hyperbolic spaces and the Cayley hyperbolic plane

## Statements (`QuaternionicCayleyMERigidity/Challenge.lean`)

Let `G` be the full isometry group of quaternionic hyperbolic space of dimension at least 2, or of the
Cayley hyperbolic plane. Every countable group that is measure equivalent to a lattice in `G` has a
homomorphism to `G` with finite kernel whose image is a lattice, and `G` is taut. Nothing is assumed
on integrability. Lattices need not be cocompact or torsion-free.

R. J. Zimmer (1980) asked about rigidity in rank one. U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193, Invent. Math. 194 (2013)) proved these cases for square integrable couplings and
wrote that "it is possible that this L^2-integrability assumption can be relaxed or removed
altogether". The paper proof is `research/quaternionic-lattices-are-measure-equivalence-rigid.md` in
SauersML/group-approximation. It has had AI review only.

## Theorems

`measureEquivalent_quaternionic_lattice`, `measureEquivalent_cayley_lattice`,
`isTaut_quaternionic_isomGroup`, `isTaut_cayley_isomGroup`
(`QuaternionicCayleyMERigidity/Solution.lean`).

## The proof

A coupling of a cocompact lattice with itself is integrable for a suitable fundamental domain, by
property (T) and hyperbolicity. Boundary maps and barycentres give maps of the space that do not
increase volume; a degree argument shows that they are isometries. The reduction of Bader, Furman
and Sauer passes to all groups. Cocompact lattices exist (A. Borel) and have property (T)
(B. Kostant, D. Kazhdan); both are proved here.

## Not formalized

That the isometry groups are `Sp(n,1)/{±1}` and `F4(-20)`.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
