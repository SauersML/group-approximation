---
rg: 2
id: two-pair-laws-of-symmetries-have-matrix-models
kind: claim
title: For three symmetries A, B, C in a tracial algebra, the joint laws of (A,B) and of (A,C) and the number τ(BC) have matrix models
distinct_from:
  pair-laws-of-three-symmetries-have-matrix-models: that asks for the joint laws of all three pairs; here the third pair is only known through one number.
  yes-no-games-tame-graphs-are-minor-closed: that is about games; this is a statement on three operators that is used for games.
artifacts:
  - notes/small-quantum-games/two-pair-laws.cpp
  - notes/small-quantum-games/two-pair-laws-strict.py
---

**In plain words.** Take three subspaces. Tell somebody all angles between the first and the second, all angles between the first and the third, and only the average overlap of the second and the third. Can infinite-dimensional geometry (with a trace) realize a list that finite dimensions cannot even approximate? No.

A *symmetry* is an operator `X` with `X = X*` and `X^2 = 1`. The *law* of a pair `(X, Y)` of symmetries in a von Neumann algebra with a trace `τ` is the family of all traces of words in `X, Y`. It is given by `τ(X)`, `τ(Y)` and the numbers `τ((XY)^n)`, `n ≥ 0`. `R^ω` is an ultrapower of the hyperfinite II_1 factor. What happens in `R^ω` can be approximated in matrices.

## Statement

Let `A, B, C` be symmetries in a von Neumann algebra with a faithful normal tracial state `τ`. Then there are symmetries `A', B', C'` in `R^ω` such that `(A', B')` has the law of `(A, B)`, `(A', C')` has the law of `(A, C)`, and `τ(B'C') = τ(BC)`.

**What it is used for.** Yes/no games on graphs that are glued from triangles: `yes-no-games-without-3-sun-split-k4-are-tame`. In particular the gem and the domino are tame.

**How the proof goes.** Fix the two laws and make `τ(BC)` as large as possible. Then `[B, C]` anticommutes with `A`. Where it is not zero, the problem is one of moving mass on an interval, and 2 by 2 matrices over functions do it. Where it is zero, the second derivative forces 2 by 2 blocks again, or one of the two subspaces contains the other. In the last case an old theorem of Fan and Pall on eigenvalues of submatrices gives the matrices.

## An upper bound for τ(BC), which is not always reached

Write the pair `(A, B)` in blocks: angles `θ` in `(0, π)`, each with a block of size 2 on which `A = diag(1, -1)` and `B = (cos θ, sin θ; sin θ, -cos θ)`, and points where `A` and `B` commute, with `θ = 0` if `A = B` and `θ = π` if `A = -B`. Let `μ_1` be the law of `θ` on the part `A = 1` and `μ_2` on the part `A = -1`. Let `ν_1, ν_2` be the same for `(A, C)`, with the angle `φ`. Then

    τ(BC) ≤ max over couplings π_1 of (μ_1, ν_1) and π_2 of (μ_2, ν_2) of
            ∫ cos θ cos φ d(π_1 + π_2) + 2 ∫ sin θ sin φ (dπ_1 dπ_2)^{1/2}.

*Proof of the inequality.* Let `E_i, F_i` be spectral projections of the angles `θ, φ` on the part `A = 1` (`i = 1`) or `A = -1` (`i = 2`), and let `v, w` be the partial isometries of the blocks of `B` and `C`, from `A = -1` to `A = 1`. Put `π_i(E, F) = τ(E_iF_i)`. The off-diagonal part of `τ(BC)` is an integral of `2 sin θ sin φ` against `Re τ(E_1 v w* F_1)`, and `E_1vw*F_1 = E_1 v E_2F_2 w* F_1`, so its trace is at most `|F_1E_1|_2 |E_2F_2|_2 = (π_1(E,F) π_2(E,F))^{1/2}`. For finer and finer partitions into rectangles the sums of these numbers converge to the integral of `(dπ_1dπ_2)^{1/2}`. ∎

The theorem above does not use this bound.

**The bound can be strict.** In 55 of 56 random examples the best matrices reach it, up to the accuracy of the computation (`two-pair-laws.cpp`). We first took the one exception for an error of the computation and expected equality in general. The referee showed that this is wrong. *Example (alien-ref-gem):* all points have weight 1. On the side `A = 1` take `cos θ = -11/61, -7/25, -1` and `cos φ = -12/13, -63/65, 1`; on the side `A = -1` only the first two of each. The bound is `9779/4225 = 2.3145...`, and only the couplings

    π_1 = (0, a, b; b, 0, a; a, b, 0),   π_2 = (0, 1; 1, 0),   a = 25/169, b = 144/169,

reach it (checked with exact fractions, `two-pair-laws-strict.py`). No tracial algebra does. Let `E_i, F_j` be the spectral projections on the side `A = 1`. Equality forces `E_iF_i = 0` for all `i` and, from equality in Cauchy-Schwarz, `E_1F_2E_1 = aE_1`. So `E_1F_3E_1 = bE_1`. On the other hand `E_1F_3E_2 = E_1(F_1 + F_2 + F_3)E_2 = E_1E_2 = 0`. So `F_3E_1F_3` and `F_3E_2F_3` have product 0, and their sum is `F_3`. Hence they are projections, and `E_1F_3E_1` has no spectrum besides 0 and 1. This contradicts `0 < b < 1`. ∎ The best matrices that we found give 2.2554.

*Open:* a formula for the largest value of `τ(BC)`.

## Known before

- If only the numbers `τ(AB), τ(AC), τ(BC)` and the traces are given, matrices suffice: T. B. Russell, arXiv:1910.01696, Theorem 4.8.
- The relation "`[B, C]` anticommutes with `A`" is a case of a relation for best strategies of Dykema, Paulsen and Prakash and of Russell.
- For sums of selfadjoint operators all three laws can be right at once: Bercovici, Collins, Dykema, Li, Timotin, arXiv:0805.4817.

We searched the web, arXiv and this repository on 16 December 2026 and found no earlier version of the statement.
