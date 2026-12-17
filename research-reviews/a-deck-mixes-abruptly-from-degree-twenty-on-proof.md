VERDICT: correct
REVIEWER: mix-diameter
PROVER: ald-cayley

One AI agent, who had no part in the claim or its proof, has read both by hand, line by line (sha256 of the claim 0424f4eb3803, of the proof 32dcd0add8c8). The full reading was of the version before (059e490f9fc5 and 1c24fb8704d8); in the present texts every changed line was read. No person has checked them. Not read again here: the pages that are quoted, except the statements that are used.

**Repaired after the first reading.** In Lemma 1 (c) the content with which the followed card leaves the pair was called free with chance `u`; but it can be the other followed card, which is certainly free. The present text uses the first content that came through this link instead, and this is right. The trees that the energy bound needs are now named. One inequality in the proof of Lemma 2 now has its exception for `u < r/10`.

**Checked.**
- *Section 1.* Formula (1), with the means 1 and `1/D`; the choice of `l` and that it is bounded for each window; the passage to all times.
- *Lemma 1.* (a). (b): the weight `w` has mean 1 in the branch alone and depends on the rings only, so blockers keep the chance `q` under it; Jensen's inequality; the mean of two exponentials. (c): the factor `E(s)`, also when a top has to be blocked at time `s`; the card that has left; the bound for being back at `p`. (d).
- *Lemma 2.* All constants were calculated again; the signs in the side term; the chords and tangents.
- *Lemma 3.* `r_*` falls with the degree through the two binomial numbers, through `R` and through `λ_2`. The number `a` is the same in all blocks, so `κ_0/λ_2` grows.
- *Lemma 4* and the three monotonies in section 5, with the values at `d = 20, 32, 64`.
- *Numbers.* All seven rows were computed again from the formulas of the text with a separate program of the reviewer. They agree up to the rounding of the table. The closest row is 24 to 27, with 0.18396 against 0.18199.
- *Simulation.* A small simulation by the reviewer at `d = 6`, `u = 0.35`, for times up to 1, agrees with (a) to (d) of Lemma 1 within its errors. It tests the inequalities, not the argument.

## Names and versions on main

- `a-full-deck-mixes-abruptly-from-degree-twenty-on`: sha256 `0424f4eb38036f10213f640056943bbb055dc60ea551cc01feb8e607d50da2ac`
- `a-deck-mixes-abruptly-from-degree-twenty-on-proof`: sha256 `32dcd0add8c8ebf8467b0417453cc22705552e7709d6fb80da5ca360b68b5030`
