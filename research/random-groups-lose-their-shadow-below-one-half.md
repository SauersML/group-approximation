---
rg: 2
id: random-groups-lose-their-shadow-below-one-half
kind: claim
root: true
title: "For every number of generators there is a density below one half at which a Gromov random group has, with probability tending to 1 along odd relator lengths, no nontrivial sofic quotient"
distinct_from:
  gromov-density-random-groups-hyperbolic-aspherical: "That says what a random group is like below density one half. This asks whether finite models can see anything of it."
  density-random-groups-no-finite-quotients-below-exp-k: "That excludes small finite quotients. This asks for the absence of all finite and all sofic quotients."
  random-groups-lose-hyperlinear-shadow-below-half: "That is the stronger statement with matrices in place of permutations."
  random-group-shadow-threshold-is-sharp: "That proves that there is a sharp threshold and that it lies between 1/6 and 1/2. This says that it is below 1/2."
artifacts:
  - notes/new-branches/typical-groups.md
---

**OPEN.** Main question of the programme "is non-approximability the rule?".

**In plain words.** If one picks the relations of a group at random, is there a point, before the group collapses to nothing, beyond which finite permutations can no longer see anything of it?

**What an answer makes possible.** If the answer is yes, groups without finite models would be the normal case among random groups, and random relations would be a machine that produces them, with a threshold like those in physics.

**Exact statement.** For every `m >= 2` there is `d < 1/2` such that the following holds. For odd `l` let `G` be the quotient of the free group on `m` generators by `(2m-1)^(dl)` (rounded down) independent random cyclically reduced words of length `l`. As `l` tends to infinity, the probability that every homomorphism from `G` to a sofic group is trivial tends to 1.

The length is odd because for even `l` every such group maps onto a group with two elements.

**Known.**
- Below density 1/2 the group is infinite, hyperbolic and torsion-free (`gromov-density-random-groups-hyperbolic-aspherical`). Above 1/2 it is trivial for odd `l`.
- Below density 1/6 it acts properly and cocompactly on a cube complex (Ollivier and Wise, *Cubulating random groups at density less than 1/6*), so it is residually finite by Agol's theorem, and therefore sofic. So `d` must be at least 1/6.
- At every positive density a random group has no nontrivial finite quotient of small order (`density-random-groups-no-finite-quotients-below-exp-k`).
- For each odd length the passage is sharp, and the place where it happens has its limit points between 1/6 and 1/2 (`random-group-shadow-threshold-is-sharp`).
- If one starts from a suitable hyperbolic group instead of a free group, the answer is yes (`near-critical-random-quotients-have-no-shadow`, `shadow-of-random-quotients-phase-change`). This uses that some hyperbolic groups are not sofic (`torsion-free-nonsofic-hyperbolic-group`).
- The typical countable group, in the sense of Baire, has no nontrivial sofic quotient (`typical-countable-group-has-no-shadow`; for limits of hyperbolic groups see `typical-hyperbolic-limit-all-or-no-shadow`).
- Between 1/6 and 1/2 we found no statement on soficity, in this graph or in one web search on 2026-12-16.

**Sub-questions.** `random-groups-lose-hyperlinear-shadow-below-half` (stronger) and `random-groups-lose-finite-shadow-below-half` (weaker). A tool for all three is `birthday-bound-for-normal-generation`.

**Who can use it.** People who study random systems of constraints: here a random system would have a solution in an infinite group and only trivial approximate solutions in finite ones.
