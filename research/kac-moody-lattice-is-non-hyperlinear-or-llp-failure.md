---
rg: 2
id: kac-moody-lattice-is-non-hyperlinear-or-llp-failure
kind: claim
title: Every simple Kazhdan Kac-Moody lattice is non-hyperlinear or its full C*-algebra fails the local lifting property
distinct_from:
  llp-non-rf-kazhdan-group-is-non-hyperlinear: that is the general dichotomy for non-residually-finite Kazhdan groups; this instantiates it at the explicit finitely presented simple Kazhdan groups of Caprace--Remy, where the alternative is sharpest because the groups are simple and have no finite-dimensional representations at all.
  simple-kazhdan-kac-moody-lattices-exist: that is the existence of the groups; this is what the programme's theorems say about each of them.
---

**Update (2026-12-15).** The dichotomy is unchanged. Ioana (https://arxiv.org/abs/2611.36797) and, independently, Roydor (https://arxiv.org/abs/2611.31147), both unrefereed preprints, show that the full C*-algebra of every group containing `F_2 x F_2` fails the LLP (`f2xf2-full-cstar-algebra-fails-llp`). If `Lambda` contains `F_2 x F_2`, then the LLP fails for this reason, and the dichotomy says nothing about whether `Lambda` is hyperlinear. It is not recorded here whether it does. The remarks below on what is published date from August 2026.

**THEOREM.**  Let `Lambda` be any group as in
`simple-kazhdan-kac-moody-lattices-exist` (e.g. `Lambda_(2,4,6)(q)`,
`q > 1764^3`).  Then exactly one of the following holds:

```text
(a) Lambda is not hyperlinear  -- and then it is an explicit finitely
    presented simple non-hyperlinear group, closing the goal;
(b) Lambda is hyperlinear, and then Lambda is NOT weakly ucp-stable, NOT
    flexibly HS-stable on hyperlinear approximations, and C^*(Lambda)
    FAILS Kirchberg's local lifting property.                      (KMD1)
```

In case (b) the failure of LLP is of a new kind: Ioana--Spaas--Wiersma's
failures come from second cohomology of relative-(T) pairs, whereas here
it would come from hyperlinearity of a simple group with no
finite-dimensional representations.  So the Kac--Moody lattices are
"forced witnesses": whichever way the goal falls for them, they are a
counterexample to something.

**Relation to Fournier-Facio--Willett Question 1.9** (arXiv:2603.18456v2:
is there an infinite property (T) group with the (L)LP?).  A Kac--Moody
lattice as above answers it positively exactly in case (a)'s complement
being false: if `C^*(Lambda)` has the LLP then `Lambda` is a simple
finitely presented Kazhdan group with the LLP AND non-hyperlinear; if it
does not, the class of (L)LP failures acquires its first members with no
finite-dimensional representations at all.  Either way the lattice
settles a published question.

**Why the dichotomy is not obviously decidable either way.**  Both sides
are consistent with everything known: no hyperlinearity proof can proceed
through finite quotients or finite-dimensional representations (there are
none), and the only known tool for hyperlinearity of groups without finite
quotients is soficity permanence (amalgams over amenable subgroups, which
Kac--Moody lattices are not: they are amalgams of finite groups of Lie
type along a chamber, `Lambda = *_(chamber) P_J`, a complex of FINITE
groups, and complexes of finite groups over non-tree nerves have no
soficity permanence theorem).  Conversely, no LLP result reaches a
Kazhdan group (`non-rf-kazhdan-group-with-llp-full-c-star-algebra`), and
no LLP refutation reaches these lattices either:
`twin-lattices-exclude-known-llp-fences` excludes every known
LLP-failure group as a subgroup, and — established 2026-08-23 —
`km-lattices-escape-all-published-llp-refutations` shows every
published refutation MECHANISM is also vacuous here (ISW Theorem A
needs finite-dimensional projective representations, killed by
Malcev + simplicity; Corollaries D/E refute only the LP, with D's
hypothesis false by `km-group-ring-h2-vanishes-for-the-lattices`).
