---
rg: 2
id: central-quotients-of-rf-groups-are-weakly-sofic
kind: claim
title: A residually finite group modulo a normal subgroup of elements with finitely many conjugates in the group is weakly sofic, central quotients included
distinct_from:
  central-quotients-of-residually-finite-groups-are-mf: that gives operator-norm matrix models of central quotients; this gives finite groups with bi-invariant metrics, and allows a normal subgroup whose elements have finitely many conjugates.
  residually-finite-doubles-are-weakly-sofic: that comes from extensions with residually finite quotient; here the residually finite group is on top and the quotient is the group that is modelled.
---

Let `L` be a residually finite group and `Z` a normal subgroup of `L` such that every element of `Z` has only finitely many
conjugates in `L`. Then `L/Z` is weakly sofic. In particular this holds when `Z` is central.

**Local form.** Weak soficity only concerns finite subsets. So `L/Z` is weakly sofic for central `Z` as soon as every finitely
generated subgroup of `L` is residually finite.

**Examples.** These groups are nonsofic by one unrefereed preprint, arXiv:2612.02968, and weakly sofic by this claim, which does not use it.

- The dyadic de Cornulier--Thom group `K_0(Z[1/2])/z(Z)` (Burton--Juschenko, Theorem A).
- The quotients of the rational Jacobi groups by the integers in the center, symplectic rank at least 5 (same paper, Theorem C).

**What it excludes.** A central quotient of a residually finite group cannot witness `hyperlinear-non-weakly-sofic-group` or
`mf-non-weakly-sofic-group`.

**Credit.** This is a short consequence of known theorems, not a new theorem. The full claim follows from Glebsky--Rivera, arXiv:0709.0026v2,
Theorem 4.3 (`glebsky-rivera-w-sofic-criterion`): in `L` a product of finitely many finite conjugacy classes is a finite set, and finite sets are
closed in the profinite topology of a residually finite group. The central case is also immediate from Glebsky, Rev. Mat. Iberoam. 39
(2023), 1097--1104, Lemma 1.2: a group is weakly sofic iff it is a subgroup of a quotient of a direct product of finite groups. Embed `L` in
the product of its finite quotients; a central element of `L` is central there. One search on 2026-12-15 found no source that states the claim.
