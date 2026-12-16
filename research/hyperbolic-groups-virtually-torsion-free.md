---
rg: 2
id: hyperbolic-groups-virtually-torsion-free
kind: claim
title: Decide whether every word-hyperbolic group is virtually torsion-free
root: true
distinct_from:
  non-residually-finite-hyperbolic-group: residual finiteness asks finite quotients to separate every nonidentity element; virtual torsion-freeness only asks them to separate the torsion, and the finite torsion-carrier criterion below makes that difference exact
  nonsofic-hyperbolic-group: a nonsofic hyperbolic group would in particular fail residual finiteness, while this root can fail as soon as one torsion element lies in the finite residual, even if the group remains sofic
artifacts:
  - research/artifacts/luck-2008-section-11-status-and-finite-torsion-test-2026-08-30.md
  - research/artifacts/high-impact-literature-roots-audit-2026-08-31.md
---

**ESTABLISHED (2026-12-15)** through `hyperbolic-vtf-decided-by-counterexample`. The answer is no: `non-virtually-torsion-free-hyperbolic-group` holds, because some hyperbolic group is not residually finite. This rests on a preprint of OpenAI, 23 September 2026, which has a Lean proof.

Decide whether every word-hyperbolic group has a torsion-free subgroup of
finite index.  This is Problem 11.1(i) in Lück's 2008 survey.

The exact residual obstruction is now isolated in
`hyperbolic-virtual-torsionfree-via-finite-residual`: a hyperbolic group is
virtually torsion-free if and only if its finite residual is torsion-free.
Equivalently, after choosing representatives of the finitely many conjugacy
classes of finite subgroups, it is enough to find **one** finite quotient
which is injective on every representative.  This is strictly weaker than
residual finiteness and turns the unrestricted problem into a finite torsion
separation problem.

## Attempts

- `hyperbolic-virtual-torsionfree-via-finite-residual` reduces the root to
  `hyperbolic-finite-residual-is-torsion-free`.  The reduction is exact; the
  remaining assertion is open.  In particular, residual finiteness is a
  sufficient condition but is not silently assumed.
- `hyperbolic-prime-torsion-residual-dichotomy` reduces the finite test
  further to representatives of prime-order subgroups and classifies every
  failure geometrically.  A prime-order residual element either lies in the
  center of the maximal finite normal subgroup, or its normal closure is a
  non-elementary subgroup of the residual with full boundary.  Thus a group
  with trivial finite radical and elementary (in particular amenable) finite
  residual is residually finite and satisfies the root.  The two unrestricted
  alternatives remain open.
- **2026-09-11, the negative answer and its equivalence.**
  `hyperbolic-vtf-decided-by-counterexample` records the negative outcome
  through `non-virtually-torsion-free-hyperbolic-group`, which previously had
  no node.  `hyperbolic-rf-question-equals-vtf-question` proves that this
  counterexample exists exactly when a non-residually-finite hyperbolic group
  exists: a deep Dehn filling of an infinite-order residual element produces
  invisible torsion.  So this root and `non-residually-finite-hyperbolic-group`
  are decided together, and the per-group distinction in `distinct_from` above
  does not survive quantification over all hyperbolic groups.
- **2026-09-12, the obstruction is cohomologically visible (lane
  ex-hyperbolic-vtf).** `chern-quillen-class-detects-all-prime-order-torsion`
  builds on every hyperbolic group a class `c in H^N(G;F_p)` that is nonzero on
  every subgroup of order `p`. It comes from the Chern classes of the regular
  representations of the finite subgroups, and virtual torsion-freeness is not
  assumed. `vtf-iff-chern-quillen-class-dies-on-finite-index` proves that `G` is
  virtually torsion-free iff these classes die on some finite-index subgroup,
  while invisible `p`-torsion makes them persistent. So a counterexample to this
  root is exactly a hyperbolic group with a persistent Chern–Quillen class.
  Consequently every good hyperbolic group is virtually torsion-free
  (`good-cocompact-proper-groups-are-virtually-torsion-free`), and
  `every-hyperbolic-group-is-good` would settle this root positively through
  `hyperbolic-vtf-via-universal-goodness`. Unreviewed.
- **2026-09-12, three reductions and one dead start (lane ex-hyperbolic-vtf).**
  (i) `non-vtf-hyperbolic-counterexample-may-be-one-ended`: finite graphs of
  groups with finite edge groups preserve virtual torsion-freeness. So this root
  holds iff it holds for one-ended hyperbolic groups.
  (ii) `simple-vertex-groups-vtf-iff-some-finite-quotient`: for hyperbolic
  triangles of finite simple groups, virtual torsion-freeness is having one
  nontrivial finite quotient. So a single quotientless member,
  `hyperbolic-simple-triangle-group-without-finite-quotients`, decides this root
  and Gromov's. Explicit candidates and the Caprace–Conder–Kaluba–Witzel search
  data are recorded there.
  (iii) `lattice-forced-torsion-dies-in-hyperbolic-quotients`: consider torsion
  forced invisible through a quotientless subgroup, such as a simple lattice in a
  product of trees. It survives a hyperbolic quotient only if that quotient is
  already non-residually finite, and never when the subgroup is simple and
  contains `Z^2`. That kills the route
  `non-vtf-hyperbolic-via-lattice-forced-torsion-quotient`. Unreviewed.
