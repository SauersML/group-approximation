---
rg: 2
id: imitation-by-matrices-is-perfect-or-guessing
kind: claim
title: A countable group that contains a copy of its own square is imitated by matrices either perfectly or no better than by guessing; the best quality q(G) is 0 or 3^(1/2) - 1, and nothing else
distinct_from:
  powers-amplify-the-error-of-matrix-imitation: that has the same dichotomy with the number 1/13; this has the best possible number, and trace error and product error separately.
  fixed-quality-suffices-for-lamplighter-groups: that also gives an honest representation close to the given imitation when the error is small; this only decides whether the group is hyperlinear, but up to the largest possible error.
  small-central-extensions-have-a-fixed-quality: that gives a group with quality at most 0.36 whose hyperlinearity is open; it does not contain all its powers as far as we know.
artifacts:
  - GroupApproximation/PerfectOrGuessing/Guess.lean
  - GroupApproximation/PerfectOrGuessing/Main.lean
  - GroupApproximation/PerfectOrGuessing/Quality.lean
---
**Setting.** `tr` is the normalized trace of matrices, `||X||_2 = (tr X*X)^(1/2)`. Let `D, t >= 0`. We say that a countable group `G` is *imitated with errors* `(D, t)` if for every finite subset `S` of `G` that contains 1 and every `eps > 0` there are unitary matrices `u_x`, `x` in `S`, of some size, with `u_1 = 1`,

`||u_y u_z - u_(yz)||_2 <= D + eps` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= t + eps` for different `y, z` in `S`.

`G` is hyperlinear if it is imitated with errors `(0, 0)`. As in `powers-amplify-the-error-of-matrix-imitation`, `q(G)` is the smallest `c` such that `G` is imitated with errors `(c, c)`. Fits, their error, and weight 1 are defined in `matrix-scores-fit-a-group-iff-hyperlinear`.

*Guessing.* Let `u_1 = 1`, and for every other `x` let `u_x` be the direct sum of an identity matrix of relative size `t` and a random unitary matrix, independent for different `x`. This uses nothing about the group. It imitates every group with errors `(D, t)`, where `t + D^2/2 = 1`. With `D = t` this is `3^(1/2) - 1 = 0.732...`, so `q(G) <= 3^(1/2) - 1` for every group.

**Statement.** Let `G` be a nontrivial countable group.

1. *(Below the line of guessing everything is perfect.)* If all direct powers `G^n` are imitated with errors `(D, t)` and `t + D^2/2 < 1`, then `G` is hyperlinear.
2. *(Powers.)* `sup_n q(G^n)` is `0` if `G` is hyperlinear, and `3^(1/2) - 1` if not.
3. *(Groups that contain their square.)* If `G` has a subgroup isomorphic to `G x G`, then `q(G) = 0` or `q(G) = 3^(1/2) - 1`. For example `q(2V) = 3^(1/2) - 1` for Brin's group `2V`.
4. *(The floor for scores.)* If `G` is not hyperlinear, then for some `n` there is a finite subset `S = S^(-1)` of `G^n` that contains 1, such that every fit of `S` with matrices of weight 1, of every size, has an error above `9 * 10^(-6)`. If `G` contains a copy of `G x G`, there is such a set in `G` itself.

**In Lean.** Guessing and parts 1 to 3 are proved in Lean 4 with Mathlib, without assumptions beyond Lean's three standard axioms (commit 71ef2538c, folder `GroupApproximation/PerfectOrGuessing`): `imitated_of_one_le` and `quality_le_guess` in `Guess.lean`; `isHyperlinear_of_imitated_powers` (part 1) in `Main.lean`; `quality_eq_zero_iff`, `iSup_quality_of_isHyperlinear`, `iSup_quality_of_not_isHyperlinear` (part 2), `quality_eq_zero_or` and `quality_brinTwoV` (part 3) in `Quality.lean`. There `G` may be any group, also trivial or uncountable. Part 4 is not in Lean. For part 1 Lean follows the first of the two proofs, with other constants. The text itself is not machine-checked, and the Lean definitions have been read by AI agents only.

**What it says.** Suppose that matrices imitate a group better than guessing by some fixed margin, however small, and that the margin is the same for all its finite pieces and for any number of independent copies of the group. Then the group can be imitated perfectly. For a group that contains its own square the copies come for free. So for such a group there is no middle ground: its finite pieces can be imitated as well as we like, or for every margin, however small, some finite piece cannot be imitated better than guessing by that margin. (A small margin is always possible: for a single finite piece with more than one element one can do slightly better than guessing. The margin goes to 0 as the pieces grow.)

**Two ideas, two proofs of part 1.** *With finite matrices.* Take the matrix of all `u(x^(-1) z)` for `x, z` in a large power of a finite set. It hardly notices a single coordinate, so cutting it along its spectrum gives an almost honest representation of `G`. An element that this representation does not see moves almost nothing, and then the comparison of lengths below gives `1 - D^2/2 <= t`. *With points at infinity.* An imitation of all powers can be extended to an imitation of the lamplighter group over `G`, at no cost. There every element can be compared with elements that are very far away. In the limit "far away" becomes a random point on which nothing depends, and what remains is an honest representation. Suppose that `G` is not hyperlinear. Then honest representations do not see some elements `c` other than 1. So for far elements `b`, and on average, `c b` and `b` look the same to everything that remains in the limit, for infinitely many such `c`. But the unitary elements `u(cb)` have small inner products `t` with each other, so their average has length at most `t^(1/2)`. The correct answers can agree with something of length `t^(1/2)` in at most the amount `t`. Agreement at least `1 - D^2/2` is what the product rule asks for. So `1 - D^2/2 <= t`.

**What it does not say.** For a group without copies of its powers nothing is claimed: Deligne's extension of `Sp(4,Z)` has quality at most 0.36, and nobody knows whether it is hyperlinear (`small-central-extensions-have-a-fixed-quality`). If it is not, its powers climb from 0.36 or less to 0.732. The number of copies, the finite set in part 4 and the finite sets on which guessing is best up to a given margin are not bounded. The number in part 4 is not optimal.

**Known before.** Checked 16 December 2026 (web searches, this repository). That agreement slightly better than chance forces a structure is the theme of inverse theorems; for finite groups see Gowers and Hatami ([arXiv:1510.04085](https://arxiv.org/abs/1510.04085)), who also treat maps that are multiplicative only with a small correlation. For the steps with points at infinity see the literature in `fixed-quality-suffices-for-lamplighter-groups`. We found no statement of this kind for hyperlinear groups.

## Attempts

This section is not part of the statement, and the review does not cover it.

- *Is there a group that is not hyperlinear but is imitated better than by guessing?* Stopped, not continued.
