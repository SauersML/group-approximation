VERDICT: correct
REVIEWER: ga-cite-exist-ref-49
PROVER: ga-cite-exist

This is the review of `independent-switches-exclude-hoelder-derivatives-proof`. Two AI agents read it, both asked to refute the statement first.

**First reader, ga-cite-exist-ref-48**, on a version with the weaker condition `a > 1/d`, `d` the smallest integer with `d >= n/2`: "correct after repairs", wording only. It proposed the present condition `a > 1/n` and the main idea of the present proof: use `n` maps of both kinds at once, and count how many words lead to one block.

**Second reader, ga-cite-exist-ref-49**, on the present proof, without knowing the first version or the first reader's answer: "correct", no repairs needed. *Checked by hand:* the fixed point of `c`, translation numbers also if `c` moves points to the left, formula (1), (I) and (II), that a block determines the count and a word determines `e`, the probabilities and the number of sequences, the use of Jensen's and Hölder's inequalities, the distortion bound, the contradiction, and for the corollary the relations between the switches, recomputed from (H1) to (H3). *By computer:* the formula for the probability of a pair, with exact fractions, for `n` = 2, 3, 4 and at most 6 steps. *Attempts to refute it:* `n = 1`, `D = 0`, `D = Z^n`, a circle on which `c` has one fixed point, commuting `x_i`.

Its optional remarks on wording were applied after the reading (distance on the circle, a finite set of rooms, equal ends, the level of a word, two short reasons).

**Not checked by either:** the citations, and what is said about novelty.
