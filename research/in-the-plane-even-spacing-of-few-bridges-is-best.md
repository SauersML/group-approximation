---
rg: 2
id: in-the-plane-even-spacing-of-few-bridges-is-best
kind: claim
title: "A square sheet with B bridges: in the limit of many bridges and long distances no placement is faster than evenly spaced ends with random partners, and groups of three are 1.5 times slower; on a ring groups of three are 4 times faster"
distinct_from:
  few-bridges-on-a-ring-best-in-groups-of-three-or-two: "That is the same question for a ring. There even spacing is far from the best. Here, on a sheet, it is the best."
  rings-and-sheets-glued-at-random-converge-strongly: "That treats a bridge at each place and all rules. Here most places have no bridge, one rule is studied, and all placements are compared."
---

**Setting.** A sheet is the square grid `(Z/L)^2` with `n = L^2` places, with opposite sides glued. `B` bridges are added, each between two places. There is no condition on them: several bridges may end at one place. Let `m = sqrt(n/(2B))`; so there is one bridge end for `m^2` places. Let `w` be the smallest eigenvalue except 0 of the Laplacian `<Lf, f> = sum over all grid edges and bridges {u, v} of (f(u) - f(v))^2`. The unevenness of a crowd that moves at rate 1 along each edge shrinks like `exp(-w t)`. We let `m -> infinity` and `B/log m -> infinity`; `log` is the natural logarithm.

**Theorem.**

1. For each placement of the bridges, `w <= (1 + o(1)) pi/(m^2 log m)`. Here `o(1)` depends only on `m` and `B/log m`.
2. Let the ends be the places whose two coordinates are multiples of `m` (an integer that divides `L`, with `L/m` even), with a uniformly random perfect matching. Then `w = (1 + o(1)) pi/(m^2 log m)` in probability.
3. Let the ends come in groups of three neighbouring places in a row, the groups evenly spaced as in 2 (their middle places are the places whose coordinates are multiples of `m sqrt 3`, now an integer that divides `L` with an even quotient; so there is one group for `3 m^2` places), with a uniformly random perfect matching of all ends. Then `w = (1 + o(1)) (2/3) pi/(m^2 log m)` in probability.

**Comparison with a ring.** On a ring with one end for `m` places, even spacing gives `w` about `pi^2/(36 m^2)`, groups of three `pi^2/(9 m^2)`, and the bound for all designs is `pi^2/(4 m^2)`. So groups of three help on a ring and do harm on a sheet.

**The reason.** On a ring the way to an end is as long as the piece, and a group blocks the ring as well as a single end does, but passes walkers on much better. On a sheet a walker finds it hard to *find* an end at all: from far away the resistance of the way to one end is `log m/(2 pi)`, the resistance of a bridge is only 1, and a group of three is as hard to find as a single end. With single ends two resistances `log m/(2 pi)` lie in a row, one on each side of the bridge. A group of three is well joined to all other groups, so there it is only one; but there are three times fewer groups. Together this gives the factor `2/3`.

**Known before.** That the time to find one of few small targets on a sheet has the factor `log m` is classical. For few small traps in a plane domain see T. Kolokolnikov, M. Titcombe and M. Ward (2005), for lattices of traps F. Paquin-Lefebvre, S. Iyaniwura and M. Ward (2021). For a ring with a fixed number of added edges the best placement is due to J. Perez and J. Shen (arXiv:2612.13631). In two short searches on 16 December 2026 we found no statement about bridges on a sheet.

**Not covered.** Groups of two (a rough calculation suggests that in this limit they are as good as single ends); the best placement for a given small `m`; grids of dimension three and more, where the resistance to an end is bounded; other groups.

**Status.** Proof in `in-the-plane-even-spacing-of-few-bridges-is-best-proof`. Part 2 rests on `rings-and-sheets-glued-at-random-converge-strongly`, and so on a preprint whose proof we did not check; parts 1 and 3 do not. One independent AI reader checked the proof by hand and found it correct after small repairs, which are made and not read again ([review](../research-reviews/in-the-plane-even-spacing-of-few-bridges-is-best-proof.md)). No human expert has checked it.
