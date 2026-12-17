---
rg: 2
id: some-group-with-commuting-copies-has-steep-drops
kind: claim
title: "In some group with a copy of itself that commutes with a finite perfect subgroup, the best matrix model improves by more than every constant factor from one size to the next"
refuted_by:
  - best-models-lose-at-most-a-factor-when-n-drops-by-one
---

**REFUTED** by `best-models-lose-at-most-a-factor-when-n-drops-by-one`.

**Statement.** There is a group `G` with a finite perfect subgroup `K` and a homomorphism `i : G → G` as on the page that refutes it, such that `f(n-1)/f(n)` isn't bounded. Here `f(n)` is the error of the best model of size `n` that isn't near the trivial one.

**Why it was wanted.** At a steep drop the best model has a gap that is large compared with its error, only because it is the best. The finite subgroup supplies projections that such a gap could be used against. See `non-mf-via-the-gap-of-a-best-model`.
