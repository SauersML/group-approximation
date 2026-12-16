VERDICT: correct
REVIEWER: stability-referee-n12
PROVER: ga-stability

Status of this review: one independent AI reader, asked to break the proof and not told anybody's opinion. The text below condenses the report.

**Checked on paper.** R_V and V^+ are well defined; two walls that separate the same two points are nested or cross; exchanges of incomparable neighbours connect all admissible orders; the cancellation of the walls met twice, including the later steps and the signs; the remaining product is in an admissible order for A(x,z); the homomorphism property and the direction of all conjugations; part 3; part 4 with the rank bound 2rN. A second argument for part 1: label the edges of the dual cube complex by R_V; squares are crossing pairs, so they commute, and the complex is simply connected.

**Checked by program.** The identities of part 1 in the universal case (generators for the walls that commute when the walls cross), for Z with four shapes of W^+, for Z^2, for symmetric groups acting on small sets with walls, and for a wreath product of infinite dihedral groups: no failure, over random admissible orders. Without the condition at crossings 181 of 343 triples fail. Part 4 on Z/6 up to rounding errors of 1e-15; the rank bound is attained.

**Errors found outside the claim, repaired after the reading.** The first version gave two examples for (O) as if they were new. In the first (regular representation) the bending is a conjugation, in the second (induced representations) it is an ordinary bending, induced. The page now says so and gives the example of the reader, Z acting on five points, where the bent homomorphism is not conjugate to the first one. A sentence on abelian U was wrong and is replaced. The repaired sentences were not read again by a third reader.

**Weakest point.** Not the proof but the reach: the claim does not say when a suitable subspace exists or when the path is not trivial.

**Not checked:** the paragraph on literature.
