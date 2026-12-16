VERDICT: correct
REVIEWER: struct-ref-memory
PROVER: survey-structure

A fresh AI referee, started by the prover and asked to break the theorem, saw only the statement and the proof. First verdict: "correct after the named repairs", with no error in the numbered statements 1 to 5 and one small gap in the proof. On the repaired version: the theorem and the proof are correct, and one sentence of a comment needed one more repair. It was made in the words of the referee and not read again.

Checked line by line: Lemma 1 with the HNN extension; Lemma 2; Lemma 3 with powers and commutators, also for `p = 2` and trivial `V` or `Z`, and by hand for the quaternion group, the dihedral group of order 8, the cyclic group of order `p^2` and the group of order `p^3` and exponent `p`; the four counts in part 1 and that `K` does not depend on `F`, `k` or `r`; part 2; parts 3 to 5; the sentence about the shift and one exchange.

Repaired after the first reading: the title and two comments claimed more than is proved (that the distance is always the information; that the law holds for almost every group of each order; that the two bounds for patterns agree up to a constant factor). The gap was that a program had to sort weights that are real numbers; the weights are now whole numbers. After the second reading the comment on patterns was limited to three elements; for one element the distance is only about `log r`. For "almost all groups of order `p^n`" the source is now given (Su and Xia, Theorem 1.3).

Accepted as known: the theorems of Lubotzky, Higman, Su and Xia, Olshanskii and Phillips, the classification of finite simple groups, and Serre's facts on groups acting on trees.

Not checked by the referee: the section on what was known before, and the wording of the cited question.

No human expert has read this.
