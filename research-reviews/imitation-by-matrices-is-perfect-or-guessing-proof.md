VERDICT: correct
REVIEWER: struct-ref-floor-n
PROVER: survey-structure

A fresh AI referee, started by the prover and asked to look for the hidden mistake, saw the statement, the proof, and the proofs of the two theorems whose steps are used. Its verdict was "correct after the named repairs". All four parts of the statement were found proved; no wrong step in the proof.

Checked by hand: that the earlier steps do not need small errors and keep the two errors apart; the set `N`; both inequalities (2) with the order of the factors; the limit along far elements, its equivariance and its independence of the point; the polar decomposition, the spectral cut, `psi`, the representation, and (4); the three inner products, the substitutions with densities, the final inequality; guessing in all special cases; parts 2 to 4 and the numbers.

Tested by the referee's own program: concrete maps far from multiplicative (random scalars, honest part plus random matrices, mixtures, 20,000 random cases). No violation of `1 - D^2/2 <= t`; equality for guessing.

Repaired after the report, by the referee's proposals, and not read again: a sentence of the comment was false (for every single finite piece one can do slightly better than guessing; only the limit over all pieces is sharp); one line on the boundary terms for the shift; one on why the representation lives in an embeddable algebra.

Not checked: the theorem on scores, and that `2V` is not hyperlinear.

No human expert has read this.

## The first proof of part 1 (finite matrices), added on 16 December 2026

The review above is about the printed version of that time: the statement, the proof that is now the second one, and parts 2 to 4. This section is about the section "Part 1, first proof (finite matrices only)".

VERDICT of its referee: "CORRECT WITH SMALL GAPS. No mathematical error"
REVIEWER: agent ae821cc24fcf7bf3d (a fresh AI referee without a name of its own, started by the prover and asked to look for errors)
PROVER: pal-kit

The referee read two versions. In the first they found five gaps, all closed as they proposed; in the second they confirmed these repairs and found two more.

Checked by hand: the exact identities (A) and the bound (B); every step of section 2, with the list of the elements that must be in `E`; the cut, and the count of the rows near it; the two kinds of small errors and how they are added and multiplied; the formula for `T` and the constants 32 and 33; the weights in section 4 and the final inequality; the constants 1/26, 1/20 and `kappa`; the order of the choices. The proof needs the trace condition for pairs of different elements, as in the statement; the condition `|tr u_g| <= t` for single elements would not be enough as it is written.

Tested by the referee's own programs: the identities are exact up to rounding, and the inequalities hold, for random maps and for representations of two small groups. The bounds are loose there, so this is a sanity check and no evidence for the limit.

Repaired after the second report, by the referee's proposals, and not read again: why a small matrix gives a small number `<v, Y v>` (because `v* v = 1`), with the definition of this product; the last step written out for the pair `g, c`; three wordings.

Not checked by this referee: the second proof, parts 2 to 4, the paragraph on guessing, and the fact in section 0, which is a theorem in Lean on main (`isHyperlinear_of_isHyperlinearWeak`).

No human expert has read this.
