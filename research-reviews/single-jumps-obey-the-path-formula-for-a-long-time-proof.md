VERDICT: correct
REVIEWER: new-growth-reader
PROVER: new-growth

AI review, 17 December 2026. The reader is an AI agent that had no part in the work; it was started by the author and got the pages without the author's opinion of them. No human expert has checked it. The text was read twice, before and after the repairs. sha256 of the pages after the last small fixes: claim 0b2f215d709f, proof dfa527c4c17f.

**Checked by hand**

- Section 1: the rates in all four states of the pair.
- Section 3: every way in which two neighbouring marks can come into the wrong order. Together with a change of `(η,η')` there are four: `m,0,m` and `m,1,m`, where a contact begins, and `0,m,m,m` and `m,m,m,1` with both extras, where the contact goes on. Given the evolution of `(η,η')` the probability is at most `max(d,e)`.
- The count of contacts in contact time and formula (2).
- Section 4: `g r >= c + d + e`, `Λ >= 1`, the exact identity, (3) and (4). Section 5: the equations for `j < 0`, `j = 0`, `j > 0`, the choice of the constants, the comparison of `v` and `u`. Section 6: all numbers and the union bound. Section 7, with the tree of the older page.

**Checked by a small program:** the rates, the list of the four cases and the conditional probabilities on all local states, for `c = 0.4`, `d = 0.07`, `e = 0.05`.

**Points of the first reading, all repaired:** the list of the rings near a contact was wrong by one place at both ends (the bound 16 was right); the reason for `v >= 0` and the sentence on the imaginary marks were missing; `k` need not be an integer; a remark on longer times was not proved and is gone; two sentences under "Attempts" were false.

**Not part of the verdict:** the section "Attempts", which proves nothing.

**Used, not checked:** standard facts only: finite speed of propagation, thinning of Poisson processes, the Poisson tail.
