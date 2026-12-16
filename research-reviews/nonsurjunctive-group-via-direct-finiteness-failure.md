VERDICT: correct
REVIEWER: ref-surjunctive
PROVER: ga-cite-rings

**What was checked.** Every step of the deduction from `ab = 1`, `ba != 1` to an injective, non-surjective automaton, the order
of multiplication, which of the two elements gives the injective map, and the match with the hypothesis of
`stable-finiteness-failure-refutes-surjunctivity` (`B = a`, `A = b`, `n = 1`).

**How.** By hand, and by script on the symmetric group `S_4` over `F_2` and `F_3`: `T_c T_d = T_(cd)`, equivariance and
`(T_c 1_{k})(1) = c(k)` hold, and the reversed product rule fails in all 80 random trials, so the order matters and is right.
Section 1 of Elek and Szabó, J. Algebra 280 (2004), was read.

**Weakest point.** The premise. This route needs only one prime, so the case `p = 2` is enough for its target.

**Changes after the review.** The reference to Elek and Szabó was corrected; the draft named the wrong journal.
