---
rg: 2
id: bad-draws-of-a-ring-with-random-bridges-are-nests
kind: claim
title: "A ring of n places with a uniformly random perfect matching: the chance that the second eigenvalue is above a given number between 2 sqrt 2 and 3 has the exact order n^(-q), with an explicit staircase q; the worst patterns are nests of bridges"
distinct_from:
  rings-and-sheets-glued-at-random-converge-strongly: "That says that a random draw is good with probability tending to 1, for many groups and all walking rules. Here one rule on one network is studied, and the question is how fast the chance of a bad draw tends to 0."
  few-bridges-on-a-ring-best-in-groups-of-three-or-two: "That treats rings where most places have no bridge. Here each place has one."
---

**Setting.** Let `n` be even. `X_n` is the ring with `n` places together with a uniformly random perfect matching, whose edges we call bridges. (A bridge may join two neighbours; then they are joined twice.) Let `A` be the sum over the three neighbours. Its largest eigenvalue is 3. Let `w(X_n)` be the second largest one, counted with multiplicity. The walk that stays with chance 1/4 and goes to each of the three neighbours with chance 1/4 has the second largest eigenvalue `(1 + w(X_n))/4`. It is known that `w(X_n) -> 2 sqrt 2` in probability.

**Nests.** A *nest* of length `k` (`k` even) consists of `k` places in a row such that the first is joined to the last, the second to the last but one, and so on. For even `k >= 4` let `L_k` be the solution `t` in `(2 sqrt 2, 3)` of

    cos((k+1) f/2) = y cos((k-1) f/2),    where  t = 1 + 2 cos f = 1/y + 2y,  0 < f < pi/(k+1),  1/2 < y < 1/sqrt 2.

There is exactly one. Let `L_2 = 2 sqrt 2`. The numbers `L_k` increase and tend to 3. For example `L_4 = 2.8393`, `L_6 = 2.8881`, `L_8 = 2.9219`.

**Theorem.** Let `q >= 1` and `L_(2q) < t < L_(2q+2)`. There are numbers `0 < c < C` with

    c n^(-q)  <=  P( w(X_n) > t )  <=  C n^(-q)      for all large even n.

For `c` one can take each number less than 1. A nest of length `2q + 2` alone is enough for the lower bound: each network with such a nest has `w(X_n) >= L_(2q+2) - C'/log n`, where `C'` depends only on `q`.

**In steps.** Let the number of steps be `-1/log((1 + w)/4)`. For `k -> infinity` the number of steps for `w = L_k` is `4 (k+3)^2/pi^2 + o(k^2)`. So, if `s` is not the number of steps of one of the `L_k`, the chance that a draw needs more than `s` steps has the order `n^(-q(s))` with `q(s) = (pi/4 + o(1)) sqrt s` for large `s`.

**Known before.** J. Friedman (2008) and J. Friedman and D. Kohler (*On the relativized Alon second eigenvalue conjecture* I to VI, 2019) show that eigenvalues above `2 sqrt(d - 1)` in random graphs come from small dense pieces ("tangles"), and find the order of the probability for `t` just above `2 sqrt(d - 1)`. Their models include a random cycle with a random perfect matching. The staircase for sums of `d` random permutations is due to C.-F. Chen, J. Garza-Vargas, J. Tropp and R. van Handel (arXiv:2405.16026, Theorem 3.6). There the worst pattern is one place with several loops. They write that the picture is specific to that model, and that others must be investigated case by case. Here is one such case, with another worst pattern; our proof of the upper bound uses their method. In two short searches on 16 December 2026 we found no statement for this network.

**Not covered.** The values `t = L_k` themselves; the constants `C`, and from which `n` on the theorem holds; other degrees.

**Status.** Proof in `bad-draws-of-a-ring-with-random-bridges-are-nests-proof`; for readers from outside in `notes/wiring-a-ring.md`. Both bounds are proved in full; only textbook facts are used. Two independent AI readers checked it by hand. The first one found a gap in an earlier upper bound. The second one went through the new proof line by line and found it correct ([review](../research-reviews/bad-draws-of-a-ring-with-random-bridges-are-nests-proof.md)). No human expert has checked it.
