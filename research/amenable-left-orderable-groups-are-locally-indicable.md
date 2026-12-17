---
rg: 2
id: amenable-left-orderable-groups-are-locally-indicable
kind: claim
title: Every amenable left-orderable group is locally indicable (Witte Morris)
distinct_from:
  strong-atiyah-passes-to-locally-indicable-extensions: that is an analytic permanence statement for locally indicable extensions; this imports the algebraic theorem that amenability plus left-orderability forces local indicability
  amenable-infinite-simple-circle-groups-fix-a-point: that is a measure argument for simple groups acting on the circle; this is Witte Morris's theorem on amenable groups acting on the line
---

**ESTABLISHED by citation** (`amenable-left-orderable-groups-are-locally-indicable-citation`).

Dave Witte Morris, *Amenable groups that act on the line*, Algebraic & Geometric
Topology 6 (2006), arXiv:math/0606232. The TeX source (`main_a.tex`) was read on MSI
on 2026-09-13.

- Theorem with label `Amenable->LocInd` (source line 208): "Every amenable
  left-orderable group is locally indicable."
- The definition used (source line 204): "A group is *locally indicable* iff each of
  its nontrivial finitely generated subgroups has an infinite cyclic quotient."
- The finitely generated form (source line 188): "Let Γ be a finitely generated,
  amenable group. Then Γ has a nontrivial, orientation-preserving action on ℝ if and
  only if Γ has an infinite cyclic quotient."
- The circle form (source line 235): "If Γ is an amenable group, and Γ has a faithful,
  orientation-preserving action on S^1, then Γ has a normal subgroup N, such that N is
  locally indicable, and Γ/N is a finite cyclic group."
  **As quoted, this needs "finitely generated"** (correction of 16 December 2026, see
  below).

The abstract (source lines 151–159) says the theorem answers a question of P. Linnell.
The printed theorem numbers were not recorded; the TeX label and the verbatim
statements above are.

**The circle form needs a finitely generated group.** `Q/Z` acts faithfully on the
circle by rotations. All its finitely generated subgroups are finite, so its only locally
indicable subgroup is 1, and `Q/Z` is not finite cyclic. For a finitely generated amenable
group `Γ` with a faithful, orientation-preserving action on the circle the statement is
true. Proof: `Γ` preserves a probability measure `μ` on the circle. So the rotation number
is a homomorphism from `Γ` to `R/Z`. An element of its kernel `K` has a fixed point, so it
fixes the support of `μ` pointwise. So `K` has a common fixed point and acts faithfully on
a line, and by the theorem `K` is locally indicable. `Γ/K` is a finitely generated subgroup
of `R/Z`, so it is `Z^a x C` with `C` finite cyclic. Let `N` be the preimage of `Z^a`. It is
an extension of a locally indicable group by `Z^a`, so it is locally indicable, and
`Γ/N = C`.
