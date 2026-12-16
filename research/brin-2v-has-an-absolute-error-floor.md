---
rg: 2
id: brin-2v-has-an-absolute-error-floor
kind: claim
title: Brin's group 2V has a finite list of elements on which every matrix network of weight 1, of every width, has an error above 10^(-9); the same holds for every countable group that contains a lamplighter group over a group that is not hyperlinear
distinct_from:
  fixed-quality-suffices-for-lamplighter-groups: that finds the list in the lamplighter group over G; this finds it inside 2V itself, because 2V contains the lamplighter group over itself.
  list-of-134-elements-has-an-error-floor: that is an explicit list in 2V without a number; this is a number for some finite list in 2V that is not constructed.
---
**Setting.** `H wr Z` is the lamplighter group over `H` as in `fixed-quality-suffices-for-lamplighter-groups`. Fits, their error, and weight 1 are defined in `matrix-scores-fit-a-group-iff-hyperlinear`.

**Statement.**

1. Let `Gamma` be a countable group with a subgroup isomorphic to `H wr Z`, where `H` is not hyperlinear. Then there is a finite subset `S = S^(-1)` of `Gamma` that contains 1 such that every fit of `S` with matrices of weight 1, of every size, has an error above `10^(-9)`.
2. Brin's group `2V` contains a copy of `2V wr Z`. So part 1 holds for `Gamma = 2V`.
3. Let `Gamma` be a countable group that contains a copy of `Gamma wr Z`, for example `2V`. If for every finite subset `S` of `Gamma` that contains 1 there are unitary matrices `u_x`, `x` in `S`, of some size, with `u_1 = 1`, `||u_y u_z - u_(yz)||_2 <= 1/13` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= 1/13` for different `y, z` in `S`, then `Gamma` is hyperlinear.

**What it says.** One group has both halves of an answer to `matrix-networks-have-an-error-floor`: a short explicit list without a number (134 elements, `list-of-134-elements-has-an-error-floor`), and a number, `10^(-9)`, for some finite list whose length we cannot bound. The better number `9 * 10^(-6)` is in `imitation-by-matrices-is-perfect-or-guessing`.
