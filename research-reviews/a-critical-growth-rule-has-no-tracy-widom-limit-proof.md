VERDICT: correct
REVIEWER: new-growth-reader
PROVER: new-growth

AI review, 17 December 2026. The reader is an AI agent that had no part in the work; it was started by the author and got the pages without the author's opinion of them. No human expert has checked it. The text was read twice, before and after the repairs. sha256 of the pages after the last small fixes: claim 37f416ac94e9, proof 9fa9799cce84.

**Checked by hand**

- (O), (C) and (L) with `r = 2`; the steps of `m` and of `Φ(h)` lie in `{-1,0,1}`; the height moves by at most 1.
- The places of height 0 evolve as oriented bond percolation, with one coin for each bond.
- Speed zero above `w_c`, and at `w_c` by continuity from above; the induction for `h_n(0) -> infinity` with its window and the order of the limits; the last step for both signs of `b`.

**Checked by a small program:** all patterns of steps on seven neighbouring heights with all coins at two neighbouring places, 11664 cases: no step outside `{-1,0,1}`, no deviation of the places of height 0.

**Point of the first reading, repaired:** title and text said that the smoothness of the speed cannot be dropped. That does not follow, because it is not proved that the variance tends to infinity. The page now says exactly what follows.

**Used, not checked:** critical oriented percolation does not percolate (Bezuidenhout and Grimmett). The section on earlier work was not checked. The count behind `|q|^z` is a heuristic and is marked as one.
