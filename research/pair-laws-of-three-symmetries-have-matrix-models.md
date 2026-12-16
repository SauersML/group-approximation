---
rg: 2
id: pair-laws-of-three-symmetries-have-matrix-models
kind: claim
title: For three symmetries in a tracial algebra, the joint laws of the three pairs can be approximated by matrices
distinct_from:
  yes-no-games-tame-graphs-are-minor-closed: that uses only the numbers τ(X_i X_j); here all moments of each pair have to be right at once.
---

**Open.** We do not know which answer to expect.

A *symmetry* is an operator `X` with `X = X*` and `X^2 = 1`.

## Statement

For all symmetries `X, Y, Z` in a von Neumann algebra with a faithful normal tracial state `τ`, all `k ≥ 1` and all `ε > 0` there are a size `d` and symmetries `X', Y', Z'` in `M_d` such that, with the normalized trace `tr`, the traces of `X', Y', Z'` differ from those of `X, Y, Z` by at most `ε`, and for `1 ≤ j ≤ k`

    |tr((X'Y')^j) - τ((XY)^j)| ≤ ε,   |tr((Y'Z')^j) - τ((YZ)^j)| ≤ ε,   |tr((X'Z')^j) - τ((XZ)^j)| ≤ ε.

These numbers determine the joint law of each pair, because in the infinite dihedral group every element is a power of `XY` or conjugate to `X` or to `Y`.

## Why it matters

- It is a multiplicative form of Horn's problem: `XZ` is the product of `XY` and `YZ`. In the additive form, for sums of selfadjoint operators, every triple of laws of `A, B, A+B` in a II_1 factor also occurs in an ultrapower of the hyperfinite II_1 factor (Bercovici, Collins, Dykema, Li, Timotin, arXiv:0805.4817).
- A positive answer implies that no yes/no game on a graph without a `K_4` minor needs infinite entanglement, and a negative answer gives a game on such a graph that does (`yes-no-games-no-k4-tame-iff-pair-laws-copy`). Sketch of the first half: such a graph lies in one that is built from triangles by glueing along edges; the best value depends only on the laws of the pairs on edges; and two pairs of symmetries with the same joint law in an ultrapower of the hyperfinite II_1 factor are conjugate, because they generate algebras of type I.
- A negative answer gives a tracial algebra without matrix models that is detected by pairs alone.
- For the 3-sun, the smallest graph where this is open, one angle per pair is enough: `three-subspaces-with-one-angle-per-pair`.

For the first moments only (`k = 1`) the answer is yes: T. B. Russell, arXiv:1910.01696, Theorem 4.8. For all moments of two of the three pairs and the first moment of the third the answer is also yes: `two-pair-laws-of-symmetries-have-matrix-models`.
