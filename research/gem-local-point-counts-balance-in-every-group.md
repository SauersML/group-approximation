---
rg: 2
id: gem-local-point-counts-balance-in-every-group
kind: claim
title: A passing rule on a group that looks the same from every element gives and takes equally, so no local count of points separates a group from finite sets
---
**Statement.** Let `G` be a countable group and `c : G x G -> [0, oo]` with `c(xg, xk) = c(g, k)` for all `x, g, k`. Then what an element gives equals
what it receives: `sum_k c(1, k) = sum_k c(k, 1)`. The same holds for the expected amounts if the rule also uses random labels whose law is
invariant under `G`.

**Proof (not reviewed; this is the well-known mass transport principle for groups).** `c(1, k) = c(k^-1, 1)`, and `k -> k^-1` is a bijection of `G`.
With random labels, the expectation of the rule is again such a function `c`.

**Why it is recorded.** A tempting plan for a simple proof: find a rule by which every point passes on a bounded amount to points near it and
everybody gains. In a finite set the total cannot grow, and a bounded rule survives small errors at no cost. The statement says that the plan
fails for every group, sofic or not.

## Attempts
- **Count clans instead of points.** Let `K = t H t^-1` be a subgroup of `H` of index `m > 1`. In `G` each `H`-orbit splits into `m` orbits of `K`. In a
  finite action there are equally many orbits of both, so none splits. This is a true imbalance. But orbits of an infinite `H` are not local, and
  the count no longer survives small errors.
- **Count colourings instead of points.** This works: an injective local rule on colourings that is not onto is a local certificate that `G` is
  not sofic, and errors are harmless. The linear case is written out in `gem-rank-one-minus-ab-proof-of-non-soficity`. It does not reach the
  average norm or the operator norm.
