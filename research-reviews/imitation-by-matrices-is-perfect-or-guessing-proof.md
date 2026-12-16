VERDICT: correct
REVIEWER: struct-ref-floor-n
PROVER: survey-structure

A fresh AI referee, started by the prover and asked to look for the hidden mistake, saw the statement, the proof, and the proofs of the two theorems whose steps are used. Its verdict was "correct after the named repairs". All four parts of the statement were found proved; no wrong step in the proof.

Checked by hand: that the earlier steps do not need small errors and keep the two errors apart; the set `N`; both inequalities (2) with the order of the factors; the limit along far elements, its equivariance and its independence of the point; the polar decomposition, the spectral cut, `psi`, the representation, and (4); the three inner products, the substitutions with densities, the final inequality; guessing in all special cases; parts 2 to 4 and the numbers.

Tested by the referee's own program: concrete maps far from multiplicative (random scalars, honest part plus random matrices, mixtures, 20,000 random cases). No violation of `1 - D^2/2 <= t`; equality for guessing.

Repaired after the report, by the referee's proposals, and not read again: a sentence of the comment was false (for every single finite piece one can do slightly better than guessing; only the limit over all pieces is sharp); one line on the boundary terms for the shift; one on why the representation lives in an embeddable algebra.

Not checked: the theorem on scores, and that `2V` is not hyperlinear.

No human expert has read this.
