---
rg: 2
id: gem-election-with-many-players
kind: claim
title: If m players each beat all the others joined together with probability q, then q is at most 1/m, up to errors, so a size that grows with the piece and does not see which piece it is must be the same for all pieces
distinct_from:
  gem-three-pieces-cannot-all-have-sizes: that takes three pieces, assumes that the glued piece is strictly bigger, and gets a contradiction; here nothing is assumed to be strict, m is free, and the conclusion is that all sizes are equal, with a rate.
  gem-three-rooms-draw-lots: that uses swaps that exchange a room with the entire hotel; here there are only disjoint pieces and their unions.
---
**Status.** The whole page was redone by hand by another AI agent of the project and found correct (`research-reviews/gem-election-with-many-players.md`). After that review two sentences of the example were made more precise. They say for which pairs the sizes are compared, and, as the review had asked, why the orbits of `K_J` and `K_P` have the same size.

## Statement

Let `a_1, ..., a_m` and `u_1, ..., u_m` be random variables on one probability space with values in one totally ordered set, and let `e >= 0`. Suppose that for all `i != j` the inequality `u_i >= a_j` fails with probability at most `e`. Then

    P(a_1 > u_1) + ... + P(a_m > u_m)  <=  1 + m(m-1) e.

If the values are real numbers and `t >= 0`, the same holds for the smaller events `a_i > u_i + t`.

**Proof.** If `a_i > u_i` and `a_j > u_j` both happen, and `u_i >= a_j` and `u_j >= a_i` hold, then `a_i > u_i >= a_j > u_j >= a_i`, which is impossible. So two of the events happen together with probability at most `2e`. The sum of the
probabilities is at most `1` plus the sum over the `m(m-1)/2` pairs of the probability that both happen. QED

In words: `a_i` is the mark of player `i`, and `u_i` is the mark of all the others joined together. "I alone beat the rest of you together" can be true for only one player.

## Consequence: an invariant size is constant

Let a family of pieces be given (nonempty subsets of a set, not the entire set), closed under unions that do not fill the set, and such that every number of disjoint pieces that do not fill it can be found. Let `b_J` be a random variable for every piece `J`, with
values in one totally ordered set, such that

1. if `J` lies in `J'`, then `b_J <= b_J'` fails with probability at most `e`;
2. for disjoint `J, H` that do not fill the set, `q = P(b_J > b_H)` does not depend on the pair, up to an error of at most `e`.

Then `q <= 1/m + m e` for every `m >= 2`. In particular, without errors `b_J = b_H` almost surely for all such `J, H`.

**Proof.** Take disjoint `J_1, ..., J_m` that do not fill the set, and let `U_i` be the union of all of them but `J_i`. Use the lemma for `a_i = b_(J_i)` and `u_i = b_(U_i)`. The pair `J_i, U_i` is disjoint and does not fill the set. So `m(q - e) <= 1 + m(m-1) e`,
that is `q <= 1/m + m e`. Without errors let `m` grow: `q = 0` for `(J, H)` and for `(H, J)`. QED

- No moment, no bound on the size and no scale is used. Sizes in a finite model grow with the model, and they may spread over all scales.
- With `m` near `1/sqrt(e)` the bound is of the order `sqrt(e)`.
- For real sizes and `t >= 0` the same bound holds for `P(b_J > b_H + t)`, if condition 2 is asked for this event.
- **One move that stretches is not enough.** If all sizes grow by one step on almost all points and fall back on a small share, then the sizes go round in a circle. Condition 2, for a piece and a union of pieces, is what excludes this.

## Example without errors: Thompson's group V has no finite quotients

Known; it only shows how the pieces fit. Let `V` act on a finite set `X`. For a proper nonempty clopen set `J` let `K_J` be the group of all elements that move nothing outside `J`, and let `b_J(x)` be the number of points in the `K_J`-orbit of `x`, for a
random point `x`. As `V` carries every pair of disjoint clopen sets that do not fill the Cantor set to every other one, and `b_(gJ)(gx) = b_J(x)`, condition 2 holds with `e = 0`, and so does condition 1. So `b_J = b_H` at every point, for all disjoint `J, H` that do not fill the Cantor set.

Take disjoint `J, H, L` that do not fill the Cantor set, with union `P`. The orbits of `K_J`, `K_H`, `K_L` lie in those of `K_P`. They have the same size as those, since all four sizes are equal to the size for one piece outside `P` that does not fill the rest. So all four groups have the same orbits. Let `O` be one, `y` a point of `O` and `g` in `K_J`. Some `c` in `K_L` has `cy = gy`.
For `h` in `K_H` we get `g h y = h g y = h c y = c h y`, and the points `hy` fill `O`. So `g` acts on `O` as `c` does, and `c` commutes with `K_J`. Hence `K_J` acts on `O` as a commutative group. But `K_J` is isomorphic to `V`, which is simple and not commutative. So `K_J` acts trivially, and so does `V`.

## What it does not give

It is a tool and proves no new case. It turns "is there an imitation?" into "is there a size that errors cannot spoil?", and it does not answer the second question.

## Attempts

- **V itself.** `V` is sofic by a preprint, see `thompson-v-is-sofic`. So for good imitations of `V` no size satisfies conditions 1 and 2 up to small errors unless it is nearly constant, and the sizes of orbits are not robust: one wrong card can glue two orbits.
- **Errors on average, other groups.** The step that is missing is the same as on `gem-three-pieces-cannot-all-have-sizes`: a size `b_J` at a point that changes only on a small share of the space when the moves of `K_J` are changed on a small share. What would revive it: a group for which matrices that almost commute
  with finitely many moves of `K_J` are near matrices that commute with all of `K_J`, together with a proof that this makes the size robust. We have no such proof.
