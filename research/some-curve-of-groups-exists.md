---
rg: 2
id: some-curve-of-groups-exists
kind: claim
title: "There is a curve in the space of countable groups with the imitation distance that joins two groups at positive distance"
distinct_from:
  imitation-distance-on-groups: "That proves that there is no such curve between two groups without nontrivial sofic quotients. This asks about all countable groups."
---

**OPEN.** The distance `d(G, H)` is defined in `imitation-distance-on-groups`.

**Status.** Work on this question was stopped by a safety filter on 2026-12-16 and is not continued. The page stays as it is.

**Exact statement.** There are a number `a > 0` and countable groups `G_t`, for `0 <= t <= 1`, such that `d(G_s, G_t)` tends to `0` when `s` tends to `t`, for every `t`, and `d(G_0, G_1) = a`.

**Known.** Along a curve the sofic radicals `Rad(G_t)` all have the same finite pieces in their multiplication tables, and no curve joins two groups that are equal to their radicals (`imitation-distance-on-groups`, part 4). The point of the sofic groups is at distance `infinity` from all others, so it lies on no such curve.

**First step.** Find two groups `G` and `H` with `0 < d(G, H) < infinity` whose sofic radicals have the same finite pieces. In all examples that we can compute with a finite distance `!= 0`, the radicals have different finite pieces. There are groups with isomorphic radicals at distance `infinity` (`sofic-radical-does-not-determine-the-imitation-degree`).

**What it would mean.** A group is given by discrete data. A curve would be a way to change a group a little, so that everything it can imitate changes only a little.
