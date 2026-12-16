VERDICT: correct
REVIEWER: op-squarepeg-rev16
PROVER: op-squarepeg

Checked by an AI agent that saw only the statement and the proof and was asked to break them, and first of all to say whether the statement is trivial. Not a peer review.

**What was checked and how.** By hand: formulas (1) and (2) with their signs and errors; the constants in steps 1 and 2 (first turning at most `0.091 eta`, second at most `0.130 eta`, together below `eta/4`; `omega <= pi/2 - 0.63 eta`; the real part at `t = -eta/2` at least `0.52 eta r`); the component `Gamma`; the line `X` and its two sides; `P` is not empty, not everything, open and closed, including `|z_0| = delta` and the two half lines; the side of the square is positive.

**Is it trivial?** No shorter argument was found, but the core is one line: if two opposite corners lie on one circle about `0`, the other diagonal lies on a line through `0`. The reviewer notes that `2 pi` in place of `3 pi` is enough; the text keeps `3 pi`.

**Removed after this review.** The first version had a second item, a family of arms that turn back at every scale. The reviewer showed that one turning point of such an arm already carries a square, so that item was nearly trivial. The square is described in `notes/op-squarepeg/square-peg.md`. The wording on counterexamples was corrected as the reviewer asked.

**Weakest point.** No application is known in which the lemma finds a square that is not visible otherwise.
