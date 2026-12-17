VERDICT: correct
REVIEWER: fo-reader-6
PROVER: found-object

**What was checked.** Every line. The count over `Z` holds for every matrix that presents the shift, essential or not, and the factors are not empty because full shifts have fixed points. Cosets: `L/M` acts freely on `M\G` with `[G:L]` orbits. The lift of `K_j -> Z/q` to a
map onto `Z` has the right preimage. The test case `Z/4Z` with five symbols, where the conclusion fails, breaks the proof at the lift and at the trivial intersection, and nowhere else. Normality of the `G_i` in `G` is not needed, only normality in the group before.

**Changes made.** Item 4 was stated with a weaker bound; the examples now say that the cited property is RFRp, which is stronger.

**Weakest point.** That the listed groups are RFRS is taken from the cited papers.
