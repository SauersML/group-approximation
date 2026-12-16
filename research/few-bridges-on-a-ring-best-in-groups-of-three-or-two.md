---
rg: 2
id: few-bridges-on-a-ring-best-in-groups-of-three-or-two
kind: claim
title: "A long ring with B bridges, at most one at each place, for long distances between them: evenly spaced ends with random partners reach one third of the best possible angle, ends in groups of three reach two thirds, pairs with a few threes come as near to it as one likes, and random places lose a factor log B"
distinct_from:
  rings-and-sheets-glued-at-random-converge-strongly: "That treats a ring with a bridge at each place, and all walking rules. Here most places have no bridge, one walking rule is studied, and the question is where the bridges should end."
---

**Setting.** A ring has `n` places. `B` bridges are added, each between two places, and each place has at most one bridge. So there are `2B` ends; let `m = n/(2B)` be their mean distance. A walker stays with chance 1/4, goes to each of the two neighbours on the ring with chance 1/4, and crosses the bridge with chance 1/4 (they stay if there is none). Write the second largest eigenvalue of this walk as `(1 + cos h)/2` with `0 < h <= pi`. We call `h` the *angle*. A ring of `N` places without bridges has the angle `2 pi/N`. For small `h` the unevenness of the worst crowd shrinks by the factor `1/e` in about `4/h^2` steps.

**1. The bound (known).** For each choice of `B` bridges `h <= 2 pi floor(B/2 + 1)/n`. So `m h <= (pi/2)(1 + 2/B)`.

**2. Evenly spaced ends.** Let the ends be the multiples of `m`, for an integer `m >= 1`, with a uniformly random perfect matching. For `s >= 0` let `r(s)` be the smallest value of `2 sqrt(1 + x^2) + sqrt(s^2 + x^2) - x` for `x >= 0`. Let `h_m` be the solution in `(0, pi/m)` of

    2 cos(m h) + s = r(s),        s = sin(m h)/sin(h).

There is exactly one. For `B -> infinity` the angle divided by `h_m` tends to 1 in probability, uniformly in `m`. No other perfect matching of these ends is better in the limit. For `m -> infinity` we have `m h_m -> pi/6`: the network is as slow as a ring of `12 m` places.

**3. Groups of three.** Let `B` be divisible by 3. Let the ends lie in groups of three neighbouring places, with gaps between the groups that are equal up to 1, and with a uniformly random perfect matching of all ends. If `B -> infinity` and `m -> infinity`, then `m h -> pi/3` in probability: the network is as slow as a ring of `6 m` places. This is four times as fast as 2.

**4. The bound is sharp.** For each `e > 0` there are `B_0` and `m_0` such that for all `B >= B_0` and `n >= 2 m_0 B` there is a choice of `B` bridges, at most one at each place, with `m h >= (1 - e) pi/2`. The ends lie in pairs of neighbours and a few groups of three.

**5. Random places.** Let the set of the `2B` ends be uniformly random, with any perfect matching. If `B -> infinity` and `m -> infinity`, then for each `e > 0`, with probability tending to 1, `m h <= (1 + e) pi/log(2B)`.

**Known before.** B. Bollobas and F. Chung (1988) studied the diameter of a ring with a random perfect matching. For random shortcuts on a ring (the small world of M. Newman and D. Watts) with `n` places and a number of shortcuts proportional to `n`, L. Addario-Berry and T. Lei (arXiv:1201.3795) show that the mixing time has the order `(log n)^2`; the long gaps that give 5 are also what makes the walk slow there. J. Perez and J. Shen (arXiv:2612.13631, 8 December 2026) prove 1 by interlacing, and show that it is sharp for a *fixed* number of added edges as `n -> infinity`, where many edges may end at one place. In 4 the number of bridges may grow with `n`, and each place has at most one. In 2, for `m = 1`, this is the known value for a ring with a bridge at each place. In five short searches on 16 December 2026 we found no statement of 2, 3 and 4 in this form.

**Not covered.** The best design for a given small `m`; the exact limit for pairs only or for random places; the time until each place has its fair share of the crowd up to a small relative error; for good designs it is longer by a factor of the order `log B`, not `log n`.

**Status.** Proof in `few-bridges-on-a-ring-best-in-groups-of-three-or-two-proof`; for readers from outside in `notes/how-few-bridges.md`. Part 2 rests on `rings-and-sheets-glued-at-random-converge-strongly`, and so on a preprint whose proof we did not check; the other parts do not. One independent AI reader followed every step and found all five parts correct; its small repairs are made ([review](../research-reviews/few-bridges-on-a-ring-best-in-groups-of-three-or-two-proof.md)), and the repaired text was not read again. No human expert has checked it.
