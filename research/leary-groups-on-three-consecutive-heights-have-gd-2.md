---
rg: 2
id: leary-groups-on-three-consecutive-heights-have-gd-2
kind: claim
title: For an acyclic aspherical flag 2-complex L, Leary's group G_L(S) has a finite 2-dimensional classifying space when S is one, two or three consecutive integers
distinct_from:
  raag-height-kernel-gd-three-criterion: that is the case where S is all of Z, where the geometric dimension is 3 for every non-contractible acyclic L; this is the opposite end, with S small.
  fg-group-of-cd-two-and-gd-three-exists: that group is finitely generated and not finitely presented; the groups here are finitely presented and have geometric dimension 2.
---

Let `L` be a finite connected flag complex of dimension 2 such that `L` and its universal cover are acyclic, with
`V` vertices, `E` edges and `F` triangles. For a set `S` of integers let `G_L(S)` be the group of I. J. Leary,
*Uncountably many groups of type FP*, arXiv:1512.06609.

**Statement.** If `S` is `{n}`, `{n, n+1}` or `{n, n+1, n+2}`, then `G_L(S)` has a presentation with `E` generators
and `2F` relators whose presentation complex is aspherical. So `G_L(S)` has geometric dimension 2: it is at most 2, and
`H_2(G_L(S)) = Z^F` is not zero.

**Status.** Proved in `leary-groups-on-three-consecutive-heights-have-gd-2-proof`, from published theorems of
Leary.

**What was known.** Brown and Leary write about their related groups `G(S)` that for most nonempty `S` they were
unable to construct a 2-dimensional classifying space (arXiv:2004.04550, Section 8). According to search
excerpts, Section 3.7 of the thesis of T. M. Brown (*Uncountably many quasi-isometry classes of groups of type FP via graphical
small cancellation theory*, University of Southampton, January 2022, eprints.soton.ac.uk/456817) gives dimension 2 when `S` is empty, a
single integer or `{0, 1}`. We looked for it again by title and author on 2026-12-16. The repository did not deliver the PDF, so we have not
read it, and the case of three integers may be there as well. The result is therefore **not claimed to be new**.

**Why it matters.** For every finite `S` the group `G_L(S)` is finitely presented, of type FH, and of cohomological
dimension at most 2, with Euler characteristic `1 - E + 2F`. If `0` is in `S` and `w` edge loops normally generate
`pi_1(L)`, Leary's presentation, after removing one generator from each pair of opposite edges, has `2F + (|S| - 1) w` relators, and the trick here saves the relators of two of
the nonzero heights. For `S = {0, 1, 2, 3}` one height is left over. So:
- if `G_L({0, 1, 2, 3})` has geometric dimension 3, it is a **finitely presented** counterexample to
  Eilenberg--Ganea, and none is known (searches of 2026-12-15);
- the groups `G_L({0, ..., k})` are candidates for `relation-gaps-are-unbounded`.
