---
rg: 2
id: dualizing-modules-from-laurent-modules
kind: claim
root: true
title: Every finitely generated Z[t, 1/t]-module that is torsion-free of finite rank as an abelian group, for example Z[1/m], occurs in the dualizing module of a duality group of dimension 3
distinct_from:
  duality-group-with-non-free-dualizing-module: that page treats the one group Z[1/2]; this page treats all finitely generated Laurent modules of finite rank and finds the whole dualizing module as an abelian group
---

A *duality group* of dimension `n` is a group `Γ` of type FP with `H^k(Γ; ZΓ) = 0` for `k ≠ n` such that the *dualizing module* `D = H^n(Γ; ZΓ)` is torsion-free as an abelian group.

**Theorem.** Let `A ≠ 0` be a torsion-free abelian group of finite rank that is a finitely generated `Z[t, 1/t]`-module for some automorphism `t`. For every `n ≥ 3` there is a duality group `Γ` of dimension `n` with a finite classifying space such that `D`, as an abelian group, is a direct sum of countably many copies of `A` and countably many copies of `Z`.

Route: `dualizing-modules-from-laurent-modules-pf`.

**Examples.** `A = Z[1/m]` for `m ≥ 2`, with `t` = multiplication by `m`. Then `D` is not free: it has elements other than 0 that can be divided by `m` for ever. More generally `A = Z[t, 1/t]/(f)` for a polynomial `f` of positive degree with `f(0) ≠ 0` whose coefficients have no common factor. This `A` is free if and only if the first and the last coefficient of `f` are `1` or `-1`.

The question behind it, its source and close work are on the page `duality-group-with-non-free-dualizing-module`, which treats `A = Z[1/2]`. The new step here is the complex for a general `A`. The splitting that gives all of `D` is a theorem of M. W. Davis (1998).

**What is not said.** The base of the construction is a circle, so only finitely many primes can be inverted in `A`. Dimension 2 is not treated.

## Status

AI proof, read in full and by hand by one AI reader, op-knots, who asked for one repair in Section 1 (how the 2-cells are attached). It is worked in. No human expert has read it. There is no Lean proof. The literature check is still running. We do not claim to be first.
