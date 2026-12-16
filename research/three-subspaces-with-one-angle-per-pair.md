---
rg: 2
id: three-subspaces-with-one-angle-per-pair
kind: claim
title: If three subspaces in a tracial algebra meet pairwise at one angle each, up to parts where they commute, then matrices can copy the dimensions
distinct_from:
  pair-laws-of-three-symmetries-have-matrix-models: that is the same question for arbitrary pairs of symmetries; here each pair has only one angle.
  two-pair-laws-of-symmetries-have-matrix-models: that copies two pair laws and one number, which is known to be possible.
---

**Open.** We do not know which answer to expect.

**In plain words.** Two planes in a space can meet at several angles. Suppose that the first and the second subspace meet only at the angle `α`, the second and the third only at `β`, the third and the first only at `γ`, apart from directions that lie in both, in one, or in neither. Write down how much of the space each part takes. In infinite dimensions, with a trace that measures dimension by real numbers, some lists are possible. Can each of them be approximated in finite dimensions?

A *symmetry* is an operator `X` with `X = X*` and `X^2 = 1`. It is the reflection at a subspace.

## Statement

Let `θ_12, θ_23, θ_13` be in `(0, π)`. Let `X_1, X_2, X_3` be symmetries in a von Neumann algebra with a faithful normal tracial state `τ`, such that for each pair `i < j` the spectrum of `X_iX_j` lies in `{1, -1, e^{iθ_ij}, e^{-iθ_ij}}`. Then for all `k ≥ 1` and `ε > 0` there are a size `d` and symmetries `X'_1, X'_2, X'_3` in `M_d` with

    |tr(X'_i) - τ(X_i)| ≤ ε   and   |tr((X'_iX'_j)^n) - τ((X_iX_j)^n)| ≤ ε

for all `i < j` and `1 ≤ n ≤ k`.

For one pair the traces are given by five numbers with sum 1: the trace of the part with the angle, and the traces of the four parts where `X_i` and `X_j` are both constant, `(1,1)`, `(1,-1)`, `(-1,1)`, `(-1,-1)`.

## Why it matters

- *If it is true*, the 3-sun is tame: no yes/no game on this graph needs infinite entanglement (`yes-no-games-on-the-3-sun-and-frustration`). The 3-sun and `K_4` with one subdivided edge are the smallest open graphs.
- *If it is false*, then `pair-laws-of-three-symmetries-have-matrix-models` is false too, and some sun, a triangle with several further questions on each side, is a graph on which infinite entanglement wins (`yes-no-games-no-k4-tame-iff-pair-laws-copy`). This would be a small game with a simple shape.

## What is known

- If one of the three pairs commutes, it is true. By Lemma 1 of the route `yes-no-games-on-the-3-sun-proof` the algebra grows at most quadratically. So it is nuclear by a theorem of Kirchberg and Vaillant (Invent. Math. 108 (1992), 635-652), and its trace is a limit of traces of matrices.
- Configurations of subspaces with fixed angles have been studied for the existence and the classification of representations: Vlasenko and Popova, Ukrainian Math. J. 56 (2004), 730-740; Popova and Samoilenko, SIGMA 2 (2006), 055, arXiv:math/0605717. There `p_ip_jp_i = λp_i` for both orders of `i` and `j`, so the two subspaces have the same dimension and no commuting parts of the kind above. We know these papers only from their abstracts and have not found our question in them. A paper of M. Vlasenko on the growth of such algebras (Methods Funct. Anal. Topology 10 (2004), 98-104) may be close to that Lemma 1; we know only its title.
