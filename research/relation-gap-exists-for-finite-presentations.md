---
rg: 2
id: relation-gap-exists-for-finite-presentations
kind: claim
title: Some finitely presented group has a finite presentation whose relation module needs fewer generators than its relators
distinct_from:
  relation-gaps-are-unbounded: that asks for gaps of every size; this is one gap of size one.
---

For a finite presentation `F/R` of a group `G`, let `d_F(R)` be the least number of normal generators of
`R` and `d(R_ab)` the least number of generators of the `Z[G]`-module `R/[R,R]`. The presentation has a
**relation gap** if `d_F(R) > d(R_ab)`.

**Statement.** Let `p, q >= 2` be coprime, `F = F(x,t)` and

`G = <x, t | x^(pq), [x^p, t x^q t^-1]>`.

Then `d_F(R) = 2` and `d(R_ab) = 1`. So `G` has a cyclic relation module and is not a one-relator group.

**Status (checked 2026-12-15).** Theorem A of an unrefereed preprint, cited in
`relation-gap-exists-for-finite-presentations-citation`. The preprint writes out the relation module only for
`p = 3, q = 2`; the general case is proved in the route. The theorem answers the relation gap problem of Gruenberg
(Problem B15 in Wall's 1979 list).

A second family, with `H_1 = Z`, is in S. V. Ivanov, arXiv:2612.00660, Theorem B(c); see
`walls-d2-problem-has-a-negative-answer`.

**What it leaves open.** Every gap proved so far is only known to be at least 1; see
`relation-gaps-are-unbounded`.
