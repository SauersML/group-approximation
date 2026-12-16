---
rg: 2
id: exact-copying-prices-of-v-and-2v
kind: claim
title: "Copying costs at least N letters in Thompson's group V, for every generating set, and about log N letters in Brin's group 2V"
distinct_from:
  local-similarity-groups-pay-linear-copying-cost: "That has a constant that depends on the generating set, for copies on disjoint sets. This removes the constant and allows all copying maps, and adds the upper bounds and the group 2V."
---

The price of copying is defined in `copying-prices-multiply`.

**1. Local similarities.** Let `X` be the space of infinite words over a finite alphabet with at least two letters and `R` a nonempty clopen subset. Let `A` be a finitely generated group of local similarities of `X` (see `local-similarity-groups-pay-linear-copying-cost`) that fix all points outside `R`. Suppose that for every nonempty open subset `O` of `R` some nontrivial element of `A` is supported in `O`, and that `A` contains an element with an attracting fixed point. Let `G` be the group of all homeomorphisms of `X`. Then

    p(N) >= N     for all N >= 1 and for every finite generating set of A.

This applies to the groups `V_R` of elements of V supported in `R`, and to the groups of elements of a Röver-Nekrashevych group `V_d(H)` supported in `R`, if they are finitely generated. (For `R = X` the statement is empty: by step 0 of the proof two copies of `A` would have disjoint places, and there is no copying map with `N >= 2`.)

**2. V.** For `A = V_R` as a subgroup of `V` with `R != X`, `N <= p(N) <= c N`. So the exponent of V is 1.

**3. 2V.** For the group `A` of elements of 2V supported in a brick `R != X`, as a subgroup of 2V, there are `c, c' > 0` with `c log N <= p(N) <= c' log N` for `N >= 2`. So the exponent of 2V is 0. The lower bound holds also for places given by arbitrary homeomorphisms. (For places given by elements of 2V the same bound is in `every-rational-copying-exponent-in-0-1-occurs`, which also has all rational exponents between 0 and 1.)
