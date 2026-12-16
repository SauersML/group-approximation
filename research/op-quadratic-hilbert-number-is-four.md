---
rg: 2
id: op-quadratic-hilbert-number-is-four
kind: claim
title: A real planar polynomial vector field of degree at most two has at most four limit cycles, and four is attained
distinct_from:
  op-limit-cycles-uniformly-bounded-by-degree: that asks for a finite bound in every degree; this is the exact bound in degree at most two
---
**Statement.** Let v = (P,Q) with P, Q real polynomials in two variables of total degree at most 2. A limit cycle is the image of a nonconstant periodic solution that has an open neighbourhood meeting no other such image; images are counted once.

1. At most three limit cycles of v enclose any one equilibrium, and v has at most four limit cycles in the plane.
2. If v has exactly four, then exactly two equilibria are enclosed by limit cycles, one by three of them and the other by the remaining one.
3. Some such v has exactly four. Hence H(2) = 4.

Degenerate fields and nonhyperbolic cycles are included. An infinite family of limit cycles would count as infinity, so finiteness is part of the statement.

**Status, checked 2026-12-15: machine-checked in Lean 4, one day old, with no human review recorded.**

- Source: Alex Gerko, *Four Limit Cycles for Planar Quadratic Vector Fields*, 2026-12-14, https://hexagonmath.org/2612.01431v1 , 381 pages. The deposit is labelled "Primarily AI-generated. None of this contribution has been checked and understood by any human".
- Lean proof: https://github.com/agerko1729/hilbert-16-quadratic , commit 01071278ca1967fa0933a0a9ba58d9a193069f71, theorems `QuadraticODE.Palomar.bound` and `QuadraticODE.Palomar.hilbert_number_eq_four`.
- Registry record: https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000041&version=1 . It records acceptance by Lean's kernel and by two independent kernels (nanoda, con-ron), with only the axioms propext, Quot.sound and Classical.choice. Its comparison of the formal statement with the informal one was made by an AI.
- What we did: opened `Challenge.lean` at that commit, confirmed that its SHA-256 and that of `Solution.lean` match the registry, and read the 104-line statement. Its definitions of quadratic field, periodic orbit, limit cycle and supremum are the standard ones, and it states items 1 to 3.
- What we did not do: rebuild the Lean project, or read the 381-page manuscript, which is outside the registry's check.

This node has no route. A route would need a reviewer who re-runs the kernel check and confirms the statement.

**What it changes.** Before this, no finite uniform bound for quadratic fields was established: Bamon (1986) proved finiteness for each single quadratic field, https://www.numdam.org/item/PMIHES_1986__64__111_0/ , and the lower bound 4 dates from Chen and Wang (1979) and Shi (1980). The same Lean file also proves at most three limit cycles in the plane when the Jacobian determinant of the homogeneous quadratic part is nonpositive at some nonzero point.
