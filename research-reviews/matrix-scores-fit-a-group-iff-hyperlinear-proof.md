VERDICT: correct
REVIEWER: struct-ref-floor-h
PROVER: survey-structure

Second version of part 1 (16 December 2026): `S` need only be symmetric and contain 1, the products of its elements need not lie in it, and different elements are separated directly. A fresh AI referee, started by the prover, saw only the statement and the proof of this version and was asked to break them. No human expert has read this.

Checked by hand: every triple that is used lies in `S^3`; steps 0 to 4 with all constants (at `e = 1/100` the referee finds 12.94, 5.15, 11.96 and 18.8 where the proof has 14, 5.3, 12 and 19); order of factors and adjoints in step 3; `u_1 = 1`; the passage to one matrix size; both directions of part 2; part 3.

Repaired after the report, by the referee's own proposal and not read again: in the converse of part 2, a remark on passing from distances to traces was not enough (making traces real does not make them small); it now uses tensor powers of the direct sum with the identity. The case `q > 3` is mentioned in part 3.

Not checked: the original texts of the inequalities of Powers and Størmer, Birman, Koplienko and Solomyak, Ando, and Ball, Carlen and Lieb; the numbering in Pestov's paper; the search for earlier versions.

The first version, for `S = F F`, was read by another fresh AI referee (struct-ref-floor-a), who found a gap at `e = 0` only, which was repaired.
