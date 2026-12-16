---
rg: 2
id: torsion-groups-built-by-a-program-l2-values
kind: claim
title: If x is a computable real number in [0, d-1), a program can build an infinite torsion group with d generators, solvable word problem, and first L2-Betti number x
distinct_from:
  torsion-groups-have-every-first-l2-betti-number: there the groups exist for every real x, by choices that are not made by a program, and nothing is said about the word problem.
  fp-groups-every-computable-value-above-degree-one: there the groups are finitely presented and the degree is at least two; the groups of degree one used there are not torsion.
---

A real number is *computable* if a program can print rational approximations with any prescribed error.

**Theorem.** Let `d ≥ 2`, and let `0 ≤ x < d - 1` be computable. There is an infinite torsion group `T` with `d` generators, with solvable word problem, and with first L2-Betti number `x`.

**What it says.** The torsion groups of `torsion-groups-have-every-first-l2-betti-number` are limits of hyperbolic groups, and their construction contains many choices of the kind "take `n` large enough". A program can make these choices: it tries all possibilities and stops when it can confirm by a finite computation that the choice was good.

**The idea.** For a hyperbolic and virtually special group the first L2-Betti number can be computed with any prescribed error, by Lück's determinant bound. And there is a finite list of words with this property: if none of them dies that is not trivial already, the value of an infinite quotient cannot jump up by more than `ε`.

**What was known.** That the approximation can be made effective for residually finite groups with solvable word problem: Löh and Uschold (arXiv:2202.03159), who treat kernels of matrices over the group ring and credit Groth (2012) for groups with solvable word problem. That every computable number `≥ 0` *arises from* some finitely generated group with solvable word problem: Pichot, Schick and Żuk (arXiv:1005.1147). We did not find a statement about torsion groups and the first L2-Betti number of the group itself; searched on 2026-12-16 by topic, a few short searches. This is not a priority claim.

**Consequence.** By Higman's theorem `T` is a subgroup of a finitely presented group.

Route: `torsion-groups-built-by-a-program-l2-values-proof`.
