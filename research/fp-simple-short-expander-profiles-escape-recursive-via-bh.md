---
rg: 2
id: fp-simple-short-expander-profiles-escape-recursive-via-bh
kind: route
title: Embed the elementary group over the group ring of 2V
target: fp-simple-short-expander-profiles-escape-recursive-bounds
requires:
  - countable-decidable-groups-lie-in-b-a
  - torsion-amplifies-to-kazhdan-expanders-over-group-rings
---

By `torsion-amplifies-to-kazhdan-expanders-over-group-rings`, item 3, the group `Λ = EL_3(F_2[2V])` is finitely
generated with solvable word problem, and for `δ = δ_0` its profile `X^δ` exceeds every recursive function infinitely
often. By `countable-decidable-groups-lie-in-b-a`, `Λ` embeds in a finitely presented simple group `P`. Choose a
finite generating set of `P`, and let `C >= 1` be a bound for the lengths in `P` of the generators of `Λ`. A finite
subgroup of `Λ` with a generating set `T` of at most `L` elements of length at most `L` is a finite subgroup of `P`,
with the same `T` of elements of length at most `CL`. So `X^δ_P(CL) >= X^δ_Λ(L)`. If `X^δ_P` were bounded by a
recursive function `R`, `X^δ_Λ(L) <= R(CL)` for all `L`, a contradiction. ∎
