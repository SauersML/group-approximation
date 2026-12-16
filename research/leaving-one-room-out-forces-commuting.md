---
rg: 2
id: leaving-one-room-out-forces-commuting
kind: claim
title: "If each of two players can hide a list of matrices in many rooms and leave any one room out, then for one of them two given unitaries almost commute"
distinct_from:
  two-tapes-one-scale: "That is the last step, for one list that already passes the test. This is the whole part of the two-tape argument that uses no group, with the choice of a side, stated so that it can be applied to other groups."
artifacts:
  - research/artifacts/two-tapes-illustrated/ideal.tex
---

This is the part of the argument for Brin's group 2V that mentions no group. It is separated here so that other groups can use it.

## Conventions

`M` is the algebra of complex `d x d` matrices, `tau` its normalized trace and `|x|^2 = tau(x*x)`.
- A *list* is a finite family `X = (x_i)` in `M`, with `|X|^2 = sum |x_i|^2`. It is *full* if `sum x_i* x_i = sum x_i x_i* = 1`. Then `|X| = 1`.
- The *covariance* of `X` is the positive operator `y -> sum_i <y,x_i> x_i` on `M`. Lists with the same covariance are called equal. After padding with zeros, they differ by a unitary change of the index.
- `X` is *symmetric* if `X` and `X* = (x_i*)` have the same covariance.
- `X` is *within r* of `Y` if some representatives, padded with zeros, satisfy `|X - Y| <= r`.
- `XY = (x_i y_j)`. A *mixture* of lists is their concatenation, weighted by the square roots of probabilities.
- `[H,X] = (H x_i - x_i H)`.

## Statement

For every `e > 0` there are a number `n >= 2` and `r > 0` such that the following holds for every `d`. Suppose that for each side `s` in `{1,2}` we are given
- a nonempty compact convex set `K_s` of covariances of symmetric full lists,
- *-automorphisms `p_1, ..., p_n` of `M` (they may depend on `s`),
- unitaries `H_s, B_s` in `M`, and put `Q_s = (B_s, B_s*)/sqrt 2`,

with these two properties.
- **(a) Hiding.** `|[H_s, p_j X]| <= r` and `|[B_s, p_j X]| <= r` for all `X` in `K_s` and all `j`.
- **(b) Leaving a room out.** Let `Z` be a symmetric mixture of products of one to three factors, each of the form `Q_s` or `p_j X` with `X` in `K_s`. If no factor uses `j = i`, then `p_i^{-1} Z` is within `r` of a list in the set `K` of the *other* side.

Then `|H_1 B_1 - B_1 H_1| < e` or `|H_2 B_2 - B_2 H_2| < e`.
