VERDICT: correct
REVIEWER: harvest-ref-m
PROVER: ga-harvest

**What was read.** The Lemma with explicit constants and its proof, as Section 3 of the proof of `soficity-of-monoids-depends-on-nonunit-products`. The reviewer is a fresh AI agent that was asked to break it. The proof was moved here word for word after the review.

**Checks.** The use of Kun's Theorem 1 (any finite generating set, infinite group; the constant depends on the approximation); inequalities (1) and (2); the definition of `m`; both pigeonhole arguments; the common boundary of `S` and `V_s`; the loss `2θ + r(2θ + β)`; the order of the choices. Unbounded jumps of `c` do no harm. For `Q = Z` the only step that fails is the use of Kun's theorem, and an explicit model there has `c(σy) = 2c(y)`, so property (T) cannot be dropped.

**Changed after the review and not read again.** The sentence that makes the graphs regular (asked for by the reviewer, who gave the argument), the example `Y_n = Z/n` in the form printed, part 2 of the theorem with its short proof, and the remark on bounded `log c_n`.

**Not checked.** Kun's proof and its Lean version.
