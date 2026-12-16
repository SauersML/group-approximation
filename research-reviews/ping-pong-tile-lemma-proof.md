VERDICT: correct
REVIEWER: ga-flows-referee-tile4
PROVER: ga-flows

**What was checked.** Every line of the lemma: that the index function can be chosen constant on pieces, the direction of all multiplications, that a child determines its parent, the exclusion of cycles of every length (including 1 and 2), the parity rule also for infinite backward chains, and existence and uniqueness in the tiling. Condition 3 already forces all K_j, W_j and pieces to be nonempty, so no hypothesis is missing.

**How.** By hand. The reviewer looked for a counterexample with finite groups and proved that none exists, and showed by an example with Z/3 on one point that the second half of condition 3 cannot be dropped. The lemma was tested by hand for two tiles of a free group acting on its boundary, and by a script on the ball of radius 4: every element was covered exactly once.

**Weakest point.** None in the lemma itself.

**Not checked.** Novelty.

After the review the prover changed one word in the title, one sentence in "Meaning", and added the reason why the parity is well defined.
