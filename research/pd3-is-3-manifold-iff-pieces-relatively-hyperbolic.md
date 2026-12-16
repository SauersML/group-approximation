---
rg: 2
id: pd3-is-3-manifold-iff-pieces-relatively-hyperbolic
kind: claim
title: An orientable PD3 group is a 3-manifold group exactly when the atoroidal pieces of its torus decomposition are hyperbolic relative to their boundary subgroups
---

Let `G` be an orientable Poincare duality group of dimension 3 over `Z`. By a theorem of Castel, `G` is the fundamental group of a finite graph of
groups with edge groups `Z^2` whose vertex groups, with their adjacent edge groups, are Poincare duality pairs of two kinds. Those of *Seifert type* are
Seifert manifolds with their boundary tori. In the *atoroidal* ones every `Z^2` is conjugate into a boundary subgroup, and no boundary subgroup has finite index.

**Theorem.** `G` is the fundamental group of a closed aspherical 3-manifold if and only if every atoroidal vertex group that is not of Seifert type is
hyperbolic relative to its boundary subgroups. (Without boundary subgroups this means: hyperbolic.)

**Meaning.** C. T. C. Wall split the question into two hopes (*Poincare duality in dimension 3*, Geom. Topol. Monogr. 7 (2004), Hopes 5.1 and 5.2; the
conjecture behind them is Kropholler's): atoroidal pieces are relatively hyperbolic, and relatively hyperbolic pieces are hyperbolic manifolds. After Cannon's
conjecture the second hope holds, when the boundary consists of tori. What is left is the first: *a three-dimensional duality group is negatively curved away
from its tori.*

**Lemma 1 (Kropholler--Roller).** Let `(K, Omega)` be a Poincare duality pair of dimension 3 in which no boundary subgroup has finite index in `K`. Then the stabilizers
of two different points of the disjoint union of the sets `K/P`, `P` in `Omega`, are not commensurable.

**What is known and what is added.** The parts are published:
- the decomposition: F. Castel, Comment. Math. Helv. 82 (2007); Kropholler; Wall for finitely presented groups;
- Lemma 1: P. Kropholler and M. Roller, *Splittings of Poincare duality groups II*, Lemma 2.2; the route repeats a proof;
- the boundary sphere: B. Tshishiku and G. Walsh, arXiv:1710.09018;
- the step from Cannon's conjecture to its relative form with tori: D. Groves, J. Manning, A. Sisto, *Boundaries of Dehn fillings*, Geom. Topol. 23 (2019);
- that the boundary subgroups are the cusps: compare J. A. Hillman, arXiv:2605.00346, Lemma 9.

Added here: putting them together. We found no source that states the theorem (searches of 2026-12-16, not exhaustive).

**An attempt at the first hope.** Attempt 8 in `every-pd3-group-is-a-3-manifold-group` fills the tori and stops at a statement that is written out there. It leaves a small lemma:
let `T_1, ..., T_k` be the boundary subgroups of an atoroidal piece `Q`. If `T_i` and `g T_j g^-1` meet only in 1, unless `i = j` and `g` lies in `T_i`, then `Q` does not split over an abelian subgroup.

**Status.** Proved in `pd3-is-3-manifold-iff-pieces-relatively-hyperbolic-proof`.
