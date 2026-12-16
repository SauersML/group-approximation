---
rg: 2
id: fpbs-weight-path-with-zero-floor-and-critical-l2-proof
kind: route
title: "Count paths at the critical point, and look at a copy of Z^2 at the weight 3/4"
target: fpbs-weight-path-with-zero-floor-and-critical-l2
requires: []
---

**At the start** nothing is kept, `T_0` is the identity, and `φ = 1`.

**At the end.** `G` contains the tree with ten links at each place, on which infinite clusters exist for `p > 1/9`. So `p_c <= 1/9`. The adjacency operator of `G` is the sum of those of the tree and of the line, so its norm is at most `6 + 2 = 8` (Kesten: `2 sqrt(9) = 6` for the tree). Connected places are joined by an
open path without repetitions, so `T_p <= sum_n p^n A^n` entry by entry. All entries are nonnegative, hence `||T_p|| <= 1/(1 - 8p)` for `p < 1/8`. At `p = p_c <= 1/9` this is at most `9`.

**At `3/4`.** Let `a` be one of the free generators and `t` the generator of `Z`. The edges of types `a` and `t` between the elements of `<a, t>` form the square lattice `Z^2`. Bond percolation on it at `p = 3/4 > 1/2` has exactly one infinite cluster (Kesten; Harris; Aizenman, Kesten and Newman), and each point is in it with the same
probability `θ > 0`. By Harris's inequality, two points of `<a, t>` are connected in `Z^2`, and so in `G`, with probability at least `θ^2`. So `sum_x T(o,x)^2` is infinite. This sum is the square of the length of `T δ_o`, so `T` is not bounded, and `φ = 0`. ∎

**Reading.** One AI agent that had not written this read the proof line by line on 16 December 2026 and found no gap. Its remarks on the wording are worked in and have not been read again. See the review of this route.
