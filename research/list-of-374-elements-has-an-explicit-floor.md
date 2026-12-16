---
rg: 2
id: list-of-374-elements-has-an-explicit-floor
kind: claim
title: There is an explicit list of 374 elements of Brin's group 2V on which every matrix network of weight 1, of every width, has an error above 10^(-1773)
distinct_from:
  list-of-134-elements-has-an-error-floor: that is a shorter list in the same group, without a number.
  brin-2v-has-an-absolute-error-floor: that has the much larger number 10^(-9), for a finite list that is not constructed.
  explicit-gap-for-linear-systems-from-2v: that is about symmetries that solve a list of equations with a sign; this is about scores tr(A_x B_y C_z) for elements of a group, and uses that number.
  matrix-networks-have-an-error-floor: that asks for the number 1/100; the number here is far smaller.
artifacts:
  - research/artifacts/matrix-scores/list374.py
  - research/artifacts/matrix-scores/list374.txt
---
**Setting.** Fits, their error, and weight 1 (`tr|M|^3 <= 1` for all matrices) are defined in `matrix-scores-fit-a-group-iff-hyperlinear`. `2V` acts on six Cantor squares, as in `linear-system-of-232-equations-separates-quantum-models`. Let `S` consist of `1` and of the 373 unknowns of the first 409 equations of list B on that page (all but the last five, which form a magic square), read as elements of `2V`: swaps of two bricks, products of two disjoint swaps, and five other products of commuting swaps. All elements of `S` have square 1.

**Statement.**

1. `S` has 374 elements, and list B says for 409 triples `{x, y, z}` in `S` that `xy = z`.
2. *(Imitation.)* For no size are there unitary matrices `u_x`, `x` in `S`, with `u_1 = 1`, `||u_y u_z - u_(yz)||_2 <= 10^(-442)` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= 10^(-442)` for different `y, z` in `S`.
3. *(Networks.)* Every fit of `S` with matrices of weight 1, of every size, has an error above `10^(-1773)`.

**What it says.** Here is an explicit list of elements of a group whose multiplication table no network which scores by traces of three matrices of weight 1 can answer perfectly, however wide it is, and the margin is a definite number. The list is within the limit of 1000 elements that `matrix-networks-have-an-error-floor` sets. The number is far too small to be seen in an experiment.

**Where the number comes from.** `10^(-440)` for the list of equations is `explicit-gap-for-linear-systems-from-2v`. The passage from equations to group elements costs a factor below 100, and the passage from unitary matrices to scores a fourth power and a factor of about `10^5`.

**Limits.** The proof uses the number on that page as it stands (read by one AI referee, by no outside expert). Nothing here is optimised.
