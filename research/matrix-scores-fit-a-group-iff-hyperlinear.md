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

1. *(Decoding.)* Let `S = S^(-1)`. If `S` has a fit with error at most `e`, where `0 < e <= 1/100`, of any size, then there are a size `d'` and unitary `d' x d'` matrices `u_x`, `x` in `S`, with `u_1 = 1`,

   `||u_y u_z - u_(yz)||_2 <= 25 e^(1/8)` whenever `y`, `z` and `yz` are in `S`, and `|tr(u_y* u_z)| <= 25 e^(1/8)` for different `y, z` in `S`.

   The set `S` need not contain the products of its elements. The constant 25 depends neither on `G` nor on `S`, `d` or `d'`. It is not optimised: the bound says something only for `e` below about `6.5e-12`.
2. *(Characterisation.)* `G` is hyperlinear if and only if every finite `S` has fits with arbitrarily small error. So if `G` is not hyperlinear, there are a finite `S` and `e_0 > 0` such that every fit of `S`, of every size, has an error above `e_0`.
3. *(Three is the border.)* If the cube is replaced by a power `q` with `0 < q < 3`, that is, `tr|A_x|^q <= 1` and so on, then every finite subset of every group has a fit with error 0. With cubes, error 0 is always possible if the bound 1 is replaced by `|S|`. (For `q > 3` parts 1 and 2 hold as for `q = 3`: the condition is stronger, and unitary matrices satisfy it.)

**What it says.** Matrices that reproduce a group table almost exactly, with the least possible weight, have no other way than to imitate the group. The proof reads the imitation off from the matrices `C_z`: their unitary parts, twisted by the powers `|C_z|^(-it)`, compared with that of `C_1` and cut along the spectrum of `|B_1|`, give the approximate representation (its size `d'` may be larger than `d`). So "which group tables can matrices score at the least weight?" is the question which groups can be imitated by matrices. There are groups that cannot: Brin's groups `nV` for large `n` (Fournier-Facio, appendix to Sauer and Schesler, [arXiv:2610.09524](https://arxiv.org/abs/2610.09524)), and the explicit group in `lamp-rooms-group-has-no-matrix-imitation`. For them the failure is not a matter of size: only more weight helps, and `|S|` is always enough, by memorising.

For finite groups and `S = G`, the theorem of Gowers and Hatami ([arXiv:1510.04085](https://arxiv.org/abs/1510.04085)) then gives a true representation close to `x -> u_x`, possibly of a slightly different dimension. For the role of the block size see `quasirandom-groups-need-large-matrix-blocks`.

**What it does not say.** `e_0` is not computed for any group. An explicit list of 134 elements, without a number, is in `list-of-134-elements-has-an-error-floor`; a list with a number is the open question `matrix-networks-have-an-error-floor`. The exponent `1/8` is what the proof gives and is probably not best possible.

**Known before.** Checked 16 December 2026 (web search, this repository). For finite operations, exact fits and another cost, Huh, Horesh and Jeong ([arXiv:2511.23152](https://arxiv.org/abs/2511.23152)) prove that the lowest cost forces a unitary regular representation; the form `tr(A_x B_y C_z)` for tables is from Huh ([arXiv:2402.17002](https://arxiv.org/abs/2402.17002)). We found no version for approximate fits with constants independent of the size, and none for infinite groups. The tools are standard: interpolation in a strip, the Powers-Størmer inequality, and Connes' way of cutting along spectral projections.

## Attempts

This section is not part of the statement, and the review does not cover it.

- *Reading the representation off without a cut.* The unitary parts of `C_z` multiply correctly only in the norm weighted by `rho = |B_1|^3`. If `rho` is far from a multiple of 1, this says nothing about most of the space. The cut along the spectrum of `rho` repairs this and costs a square root in the exponent. A direct proof that a near-optimal fit can be changed into one with `|B_1|` close to 1 would give a better exponent.
- *An explicit number for the lamp group.* The proof that this group has no matrix imitation is effective in principle, so part 1 turns it into an explicit `e_0`. The list then has far more than 1000 elements, because the argument copies a move about `10^8` times. A proof with few copies would revive it.
