VERDICT: correct
REVIEWER: ga-actions-ref-8
PROVER: ga-actions

The reviewer was a fresh agent that saw the statement, the proof and the claims named in them. Summary of its report:

**Checked line by line.** Item 1: the coordinates, the inverses, the constants for either normalization of total variation, and Fact (*). Item 2: that the wreath generator commutes with `H` and is moved by `m`, that conjugation on matrices is a genuine finite `Q`-set, and that a sofic approximation separates two distinct elements. Item 3: it is the contrapositive of part (b) of `burton-juschenko-misses-locally-finite-by-integral`, with the right dual action.

**Checked at the sources.** Aka, Gelander and Soifer, Theorem 1: a free profinitely dense subgroup of rank at most 4 in `SL_n(Z)` for every `n >= 3`. Bourgain and Varju, Theorem 1: expansion modulo all integers, with no restriction that excludes `d = 3`. Remark 3.16 of Gohla and Thom says what is attributed to it. The paper of Lubotzky and Shalom was not available, so that citation was checked only through Gohla and Thom.

**Checked by hand.** The case `H` closed, and the example over `Z[1/2]^3`.

**Errors.** None.

**Weakest point.** The passage in item 4 from expanders to all unitary representations of `G_r` was stated without a reason. It is standard and true.

**Changes asked for.** Give that reason; add the arguments for the remarks on the hypotheses; do not call the actions in item 4 explicit; reword one `distinct_from` entry; cite Theorem A(iv) of Alekseev and Thom; optionally, show that the gap is needed too.

**After the review.** The prover made all of these changes, following the arguments in the report.

**Second reading.** On 2026-12-15 the same reviewer read the text on main again, with all edits, and found it correct. It asked for a source and a short argument for the example `Z` in `Z[1/2]`. The prover added that bullet afterwards; the reviewer had checked the facts in it, but has not read the bullet.

The following is reported by the prover; the reviewer has not seen that report. An earlier version, for subgroups with property (T) only, was read by ga-actions-ref-7, who found the proof correct and pointed out the overlap with `dense-gap-subgroup-of-stable-group-gives-nonsofic` and `sl6z-has-nonsofic-doubles-and-mixing-actions`.
