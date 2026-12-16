---
rg: 2
id: matrix-scores-fit-a-group-iff-hyperlinear
kind: claim
title: Traces of products of three matrices with bounded cubes can fit every finite part of the multiplication table of a countable group arbitrarily well if and only if the group is hyperlinear, because every sufficiently good fit, of any size, yields an approximate unitary representation
---
**Setting.** `G` is a countable group and `S` a finite subset with `1` in `S`. `tr` is the normalized trace on `d x d` matrices, `|A| = (A*A)^(1/2)`, `||A||_2 = (tr A*A)^(1/2)`. A *fit* of `S` with error `e` consists of a size `d` and complex `d x d` matrices `A_x, B_x, C_x` for `x` in `S` with

- `tr|A_x|^3 <= 1`, `tr|B_x|^3 <= 1`, `tr|C_x|^3 <= 1`, and
- `|tr(A_x B_y C_z) - T(x,y,z)| <= e` for all `x, y, z` in `S`, where `T = 1` if `xyz = 1` and `T = 0` otherwise.

**Claim.**

1. *(Decoding.)* Let `S = S^(-1)`, and let `S` have a fit with error at most `e > 0`, of any size. Then there are a size `d'` and unitary `d' x d'` matrices `u_x`, `x` in `S`, with `u_1 = 1`,

   `||u_y u_z - u_(yz)||_2 <= 14 e^(1/4)` whenever `y`, `z` and `yz` are in `S`, and `|tr(u_y* u_z)| <= 14 e^(1/4)` for different `y, z` in `S`.

   The set `S` need not contain the products of its elements. The constant 14 depends neither on `G` nor on `S`, `d` or `d'`. The bound says something for `e` below `14^(-4)`, about `2.6e-5`, and in this range 14 may be replaced by 13.1.
2. *(Characterisation.)* `G` is hyperlinear if and only if every finite `S` has fits with arbitrarily small error. So if `G` is not hyperlinear, there are a finite `S` and `e_0 > 0` such that every fit of `S`, of every size, has an error above `e_0`.
3. *(Three is the border.)* If the cube is replaced by a power `q` with `0 < q < 3`, that is, `tr|A_x|^q <= 1` and so on, then every finite subset of every group has a fit with error 0. With cubes, error 0 is always possible if the bound 1 is replaced by `|S|`. (For `q > 3` parts 1 and 2 hold as for `q = 3`: the condition is stronger, by Jensen's inequality, and unitary matrices satisfy it.)
4. *(Every finite list by itself.)* Let `S = S^(-1)`. Call a triple `(x,y,z)` in `S^3` *linked* if `xy`, `yz` or `zx` is in `S`. Let `e(S)` be the infimum, over all sizes, of the largest error of a fit on the linked triples only, and `D(S)` the infimum, over all sizes, of the numbers `D` for which there are unitary matrices `u_x` with `u_1 = 1`, `||u_y u_z - u_(yz)||_2 <= D` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= D` for different `y, z` in `S`. Then

   `e(S) <= 3 D(S)` and `D(S) <= 14 e(S)^(1/4)`.

**What it says.** Matrices that reproduce a group table almost exactly, with the least possible weight, have no other way than to imitate the group. How well a finite list can be scored and how well it can be imitated are the same question up to a fixed power (part 4). The proof reads the imitation off from the matrices `C_z`: their unitary parts, twisted by the powers `|C_z|^(-it)`, compared with that of `C_1` and cut along the spectrum of `|B_1|`, give the approximate representation (its size `d'` may be larger than `d`). So "which group tables can matrices score at the least weight?" is the question which groups can be imitated by matrices. There are groups that cannot: Brin's groups `nV` for large `n` (Fournier-Facio, appendix to Sauer and Schesler, [arXiv:2610.09524](https://arxiv.org/abs/2610.09524)), and the explicit group in `lamp-rooms-group-has-no-matrix-imitation`. For them the failure is not a matter of size: only more weight helps, and `|S|` is always enough, by memorising.

For finite groups and `S = G`, the theorem of Gowers and Hatami ([arXiv:1510.04085](https://arxiv.org/abs/1510.04085)) then gives a true representation close to `x -> u_x`, possibly of a slightly different dimension. For the role of the block size see `quasirandom-groups-need-large-matrix-blocks`.

**What it does not say.** `e_0` is not computed for any group. An explicit list of 134 elements, without a number, is in `list-of-134-elements-has-an-error-floor`; a number that is the same for all groups, without control over the list, is in `fixed-quality-suffices-for-lamplighter-groups`; an explicit list of 374 elements with the number `10^(-1773)` is in `list-of-374-elements-has-an-explicit-floor`; at most 1000 elements with the number 1/100 is the open question `matrix-networks-have-an-error-floor`. The exponent `1/4` is what the proof gives; the natural guess is `1/2`.

**Known before.** Checked 16 December 2026 (web search, this repository). For finite operations, exact fits and another cost, Huh, Horesh and Jeong ([arXiv:2511.23152](https://arxiv.org/abs/2511.23152)) prove that the lowest cost forces a unitary regular representation; the form `tr(A_x B_y C_z)` for tables is from Huh ([arXiv:2402.17002](https://arxiv.org/abs/2402.17002)). We found no version for approximate fits with constants independent of the size, and none for infinite groups. The tools are standard: interpolation in a strip, the inequality of Araki and Yamagami, and Connes' way of cutting along spectral projections. The same cut is used to pass from almost synchronous quantum strategies to tracial ones (Vidick, [arXiv:2103.02468](https://arxiv.org/abs/2103.02468); Marrakchi and de la Salle, [arXiv:2307.08129](https://arxiv.org/abs/2307.08129)).

## Attempts

This section is not part of the statement, and the review does not cover it.

- *Reading the representation off without a cut.* The unitary parts of `C_z` multiply correctly only in the norm weighted by `rho = |B_1|^3`. If `rho` is far from a multiple of 1, this says nothing about most of the space. The cut along the spectrum of `rho` repairs this and costs a square root: before the cut the errors are of the order `e^(1/2)` or `e^(1/3)`, after it `e^(1/4)`. A direct proof that a near-optimal fit can be changed into one with `|B_1|` close to 1 would give a better exponent.
- *An earlier version* compared the moduli in the 1-norm and had `25 e^(1/8)`.
- *An explicit number for the lamp group.* The proof that this group has no matrix imitation is effective in principle, so part 1 turns it into an explicit `e_0`. The list then has far more than 1000 elements, because the argument copies a move about `10^8` times. A proof with few copies would revive it.
