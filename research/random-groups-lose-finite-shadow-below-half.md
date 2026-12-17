---
rg: 2
id: random-groups-lose-finite-shadow-below-half
kind: claim
title: "For every number of generators there is a density below one half at which a Gromov random group has, with probability tending to 1 along odd relator lengths, no nontrivial finite quotient"
distinct_from:
  random-groups-lose-their-shadow-below-one-half: "That is the stronger statement about sofic quotients."
  density-random-groups-no-finite-quotients-below-exp-k: "That excludes finite quotients of small order at every positive density. This excludes all of them at one density."
---

**OPEN.** The weaker version of `random-groups-lose-their-shadow-below-one-half`, in the same model.

**Exact statement.** For every `m >= 2` there is `d < 1/2` such that, as odd `l` tends to infinity, the probability tends to 1 that the random group with `m` generators and `(2m-1)^(dl)` relators of length `l` has no nontrivial finite quotient.

**Known.** Such a `d` is at least 1/6, because below 1/6 a random group is infinite and residually finite. Finite quotients of small order are excluded at every positive density (`density-random-groups-no-finite-quotients-below-exp-k`).

**What it would mean.** At this density random relations give infinite hyperbolic groups that are not residually finite.

## Attempts

- **Plant a fixed obstruction** (16 December 2026). **Failed, by a count that is not a proof.**
  - *What was tried.* Take one fixed finite pattern of relations that excludes finite quotients, and hope that a random group contains it.
  - *Where it died.* A pattern with `n` edges and `r` triangles, each triangle a different relator, is expected only if every part of it has fewer than `n/(3(1-d))` triangles on its `n` edges. For `d < 1/2` this is fewer than two triangles for each edge on average, which looks too thin for an obstruction.
  - *What would have to be true for it to live.* The pattern uses one relator many times, or grows with `l`. The count does not cover these cases.
- **Add up the chance of survival over all finite simple quotients.** **Failed below a density near one quarter.**
  - *What was tried.* For fixed `l` a quotient matters only through the set of words of length `l` that it kills. There are finitely many such sets, so the sum is finite, and the size of the quotient disappears from the problem.
  - *Where it died.* For `d < log m / (4 log(2m-1))` the expected number of surviving sets tends to infinity (`finite-group-dimension-is-near-a-quarter-or-more`). This says nothing about the typical random group; the average can be large because of a very rare event.
  - *What would have to be true for it to live.* **Open:** count only the sets that appear on the `2K` words actually drawn, `K` the number of relators, or only the maximal sets. Neither is excluded at any density below `1/2`.
- **Densities between `1/4` and `1/2`, and relators of many lengths.** **Stopped unfinished.** Nothing follows in either direction.
