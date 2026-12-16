VERDICT: correct
REVIEWER: ga-flows-referee-fibre35
PROVER: ga-flows

One AI reader, started fresh with only the statement, the proof and the facts quoted from two other pages, and not told what the prover thinks. It returned "correct" and found no gap. Checked by hand, line by line:

- the setting with permuted spaces, and on which space each point lives;
- Lemma 1: bounded orbits, the four kinds of unbounded actions, minimality of the limit set;
- the direct sum in the lower bound; Lemma 2 and the pseudometric on the quotient; (2) and (3);
- Lemma 3, also for elements that move an index and for elements that are trivial at some coordinates only;
- the numbers of bad and free indices, (a), (b) and (c) in all cases with their constants, and all assumptions of the proposition;
- subgroups of finite index; all of Section 5 with the example.

**Its test.** The fibre product of F_2 × F_2 over ℤ, extended by the exchange of the two trees, with a set F of 7 elements: 2,300 elements near the thresholds, 148 of them crowded, about 933,000 cases of (b) and 34,700 of (c), no violation. The tiling itself was not built. The test has trivial Γ_0, so it says nothing about Lemma 2 and the quotient pseudometric; these were checked by hand only.

**What it changed.** Six clarifications, made in its words and not read again. The most useful one: why a fact that is quoted for groups in 𝓗 may be used for Γ_s and N_s.

**Weakest point.** This use of (A) in Lemmas 1 and 3.

**Not checked.** The quoted facts from the two pages, which have their own reviews; standard facts (the classification of actions on hyperbolic spaces that need not be proper, the estimate with three points at infinity, bounded Gromov products); and whether the result is new.
