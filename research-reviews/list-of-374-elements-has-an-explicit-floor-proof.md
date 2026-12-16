VERDICT: correct
REVIEWER: struct-ref-floor-l
PROVER: survey-structure

A fresh AI referee, started by the prover, saw the statement, the proof, the list of equations, and the two statements that are used, which were given as known. No human expert has read this.

Checked by hand: the tensor product with the complex conjugate; the nearest signs; all orders of the three unknowns; the two commuting symmetries, with the second-order bounds for the traces; the change of a subspace of relative size `52 D^2`; the magic square with its sign and all commutators; the total `96 D`; both final inequalities.

Checked by the referee's own program, independent of `list374.py`: 414 equations with three different unknowns each; the last five are the square; the first 409 have right side 1 and contain exactly 373 unknowns; these are different elements of `2V`, not 1, with square 1; all 409 equations hold in both orders.

Repaired after the report, by the referee's proposals and not read again: the definition of `S` (the first 409 equations; four of the last five also have right side 1), and wording.

Not checked: the two statements that are used.
