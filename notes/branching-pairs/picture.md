# Two sides that finite matrices cannot tell apart

*A plain page about `branching-kazhdan-pairs-have-equal-commutants`, 16 December 2026.*

![A branching pair](branching-pair.svg)

**In one sentence.** If each of two groups of moves can be carried into the other, and one of them in several ways, and both have a spectral gap (property (T)), then in every imitation by finite matrices whatever commutes with one group commutes with the other.

## The picture

`A` and `D` are two groups of moves inside a larger group. To *carry* `D` by a move `x` means to do `x` backwards, then a move of `D`, then `x`. The result is a copy of `D` in another place.

In a **branching pair**

* a move `y` carries `A` into `D`, and `y` backwards does so too;
* two moves `x_1` and `x_2` carry `D` into `A`, forwards and backwards;
* the step from one to the other, `x_1` backwards and then forwards with `x_2` (in formulas `x_1^(-1)x_2`), also carries `D` into `A`, forwards and backwards.

`A` and `D` may overlap, and their moves need not commute.

**Theorem.** Suppose that `A` and `D` have property (T). Imitate the large group by finite unitary matrices, better and better. Then a matrix that commutes with `A`, up to an error that disappears, also commutes with `D`, and the other way round.

## Why it is true without errors

Let `C(A)` be the set of all matrices that commute with `A`. It is a space with a finite dimension. If `D` is carried into `A` by `x`, then what commutes with `A` commutes with the carried copy of `D`. So `C(A)` lies in `C(D)`, turned by `x`. By `y`, `C(D)` lies in `C(A)`, turned. Each space fits into the other, so the dimensions are equal, and *fits into* becomes *is*. So `C(A)` is `C(D)` turned by `x_1`, also `C(D)` turned by `x_2`, and also `C(D)` turned by the step between them. Turn back and compare: `C(A) = C(D)`.

For infinite matrices this fails, because an infinite space can fit into a smaller part of itself.

## Why it survives small errors

With errors "dimension" means nothing, since a small error can change it completely. A fair game takes its place. Two players choose lists of matrices, and a list that plays against itself gets exactly one half. Suppose that some matrix `b` commutes with `A` and not with `D`. The moves give many places, called rooms, and in one of them we hide `b`. A player inside the rooms does not feel it, but the score of the list rises above one half by a fixed amount, however large the matrices are. The best list cannot be beaten in this way, a contradiction. Property (T) is used for one thing: it lets us make a list calm by averaging, without moving it far.

## An example

Take 3 x 3 matrices whose entries are polynomials in three letters `x_1, x_2, x_3`; that is `A`. For `D` replace `x_2` by `1/x_2`. As groups they are different: in `A` nobody can divide by `x_2`. But they are a branching pair. The moves come from the quadratic forms `p u^2 + q uv + r v^2` and the changes of the two letters `u` and `v`.

So matrices that imitate the large group cannot tell multiplying from dividing. For exact finite systems this is familiar: there `1/x` is one of the powers `x, x^2, x^3, ...`. The theorem says that approximate systems do not escape.

This gives groups that finite matrices cannot imitate at all. Take two copies of the large group and glue them along `A`. The two copies of a move `g` that carries `A` over itself differ by something that commutes with `A`. In every imitation it must then commute with `D`, and in the group it does not (`doubles-over-branching-kazhdan-pairs-nonhyperlinear`).

## What it replaces

These groups were known: they are the wreath products and doubles of Kun and Thom, https://arxiv.org/abs/2608.06222, and that matrices cannot imitate them follows from the theorem of Liu and of Alekseev, Liu and Thom on internal commutants, https://arxiv.org/abs/2609.37761. In this repository 79 claims depended on that theorem in the morning of 16 December. With the theorem on pairs, 44 of them have a second proof. The other 35 are listed, with reasons, at the end of `kazhdan-commutants-are-internal`. What each method can reach is in [what-each-method-reaches.md](what-each-method-reaches.md).

The older theorem says more: it describes the commutant of one group with property (T), without a partner. The theorem on pairs needs a partner.

## Status

Written proof. Each part was read by one fresh AI agent of the same project; none found a gap in the main chain. No human expert has read it, and it is not in Lean. A related statement about rooms, for the case that `b` commutes with everything in the other rooms, is in Lean (`no-rooms-in-matrix-algebras`). We found no earlier version of the theorem on pairs in two web searches on 16 December 2026.
