---
rg: 2
id: permanent-has-cubic-border-determinantal-bound
kind: claim
title: "For large m the permanent of an m x m matrix is not a limit of determinants of affine-linear matrices of size smaller than c m^3, with an absolute constant c > 0 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A cubic lower bound for border determinantal complexity of the permanent*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-cubic-lower-bound-for-border-determinantal-complexity-of-the-permanent-September-24-2026/A-cubic-lower-bound-for-border-determinantal-complexity-of-the-permanent-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**Statement.** For a polynomial `f` over the complex numbers let `n` be the least size for which `f` is a limit, coefficient by coefficient, of determinants of `n x n` matrices with affine-linear entries. For the permanent of an `m x m` matrix of variables this number is at least `c m^3` for all `m >= 1408`, with `c = 1/(5529600 e)`. In particular the permanent is not
itself such a determinant of smaller size.

**A later theorem.** OpenAI, [*Circuit lower bounds for Hamiltonian cycle and the permanent*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf), 24 November 2026, Theorem 1.1: there is an absolute constant `c > 0` such that over every field of characteristic different from 2, for all `m` above a bound that depends only on the characteristic, arithmetic circuits for the `m x m` permanent need at least `exp(c (log m)^2 / (log log m)^2)` gates, even if they only approximate the coefficients of degree `m`. As that paper notes, a bound of the same form, with another absolute constant, follows for the size of determinants. See also `vp-is-not-vnp-over-any-field`.

**The question it answers.** The permanent against the determinant. Known were the bound `m^2/2` for exact representations (Mignon and Ressayre) and for limits (Landsberg, Manivel and Ressayre). From above, the size `2^m - 1` is enough (Grenet).

**What it gives us.** No page of ours uses the theorem yet. As the paper notes, it also gives a lower bound of the order `m^3` for the number of vertices, and of edges, of algebraic branching programs for the permanent.

**What it leaves open.** The true growth of this number between these bounds and `2^m - 1`.
