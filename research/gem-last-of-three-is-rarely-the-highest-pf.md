---
rg: 2
id: gem-last-of-three-is-rarely-the-highest-pf
kind: route
title: Read the row backwards, and bound the weight of the rows whose middle member is highest from below by telescoping cubes
target: gem-last-of-three-is-rarely-the-highest
requires: []
---
Notation and statement are on the page `gem-last-of-three-is-rarely-the-highest`. The text below stood on that page when it was reviewed. The review was made by another AI agent, by hand; no human expert has read it, and it is not in Lean.

**Argument.**

1. The row `(v*, b*, a*)` has the same probability as `(a, b, v)`. So `m` is also the probability that `j(a) > j(b)` and `j(a) > j(v)`. Let `F` be the event that `j(b) >= j(a)` and `j(b) >= j(v)`. The three events exclude each other, so `2m + P(F) <= 1`. It remains to show `P(F) >= 1/6`.
2. For a label `t` let `S_t` be the sum of `u u*` over the members with label `t`, and `N_t` the same sum over all labels higher than `t`. As `Y` is symmetric, these are also the sums of `u* u`. The `S_t` are nonnegative and add up to `1`.
3. Let `b` have the label `t`, and `N = N_t`. The rows in `F` with this member in the middle have together the probability `tau((1-N) b* (1-N) b)`. Multiplying out gives
   `2 tau((1-N) b* (1-N) b) = |b|^2 + |b - N b - b N|^2 - tau(N^2 b b*) - tau(N^2 b* b)`.
   Leave out the second term and add up over all `b`: `2 P(F) >= 1 - 2 sum_t tau(N_t^2 S_t)`.
4. `N_{t-1} = N_t + S_t`, so `tau(N_{t-1}^3) = tau(N_t^3) + 3 tau(N_t^2 S_t) + 3 tau(N_t S_t^2) + tau(S_t^3) >= tau(N_t^3) + 3 tau(N_t^2 S_t)`. Add up over `t`. `N` goes from `0` at high labels to `1` below all labels. So `3 sum_t tau(N_t^2 S_t) <= 1`, and `P(F) >= 1/2 - 1/3 = 1/6`.

In a picture: pile up the list by labels, highest first. The squares of what lies above form a pyramid, and a pyramid is a third of its cube. The member in the middle has two neighbours and loses half a pyramid to each.

**Best possible.** Let a walker on a long interval of integers make steps that are uniform in `-r..r`, and let the label of a step be twice its midpoint. The steps, as multiples of matrix units, form a full symmetric list (at the two ends some steps are replaced by standing still, which matters less and less as the interval grows). For large `r` the share of the steps at a point with a label at most that of the step `b` is about `q` at one end of `b` and about `1 - q` at the other, with `q` uniform. So `P(F)` tends to the integral of `q(1-q)`, which is `1/6`, and `m` to `5/12`.
