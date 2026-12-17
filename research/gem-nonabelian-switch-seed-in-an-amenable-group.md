---
rg: 2
id: gem-nonabelian-switch-seed-in-an-amenable-group
kind: claim
title: A finitely presented amenable group contains a finitely generated subgroup B, a proper conjugate L of B inside B, and a finite non-abelian group E inside B that commutes with L, so this seed alone cannot defeat any imitation
distinct_from:
  gem-centralizer-seed-forces-metric-growth: there the group G_0 has cyclic V and U and its switches lie outside U; here the switches form a non-abelian finite group inside the big subgroup, which is the stronger form of the seed used when one counts dimensions of centralizers.
  gem-hotel-programs-must-be-non-amenable: that is a general statement on arguments that use only part of the relations of a hotel; this is one explicit small group for testing.
---

**Status.** Proved in the route `gem-nonabelian-switch-seed-in-an-amenable-group-proof`. Another AI agent of the project read the proof
and found it correct. It uses two theorems from the literature, which were not checked again: Houghton's groups on three or more rays are
finitely presented (Brown), and amenable groups have quasidiagonal group C*-algebras (Tikuisis, White and Winter). No human expert has
read it, and it is not in Lean.

## The idea it closes

Let `B` be a finitely generated subgroup of `G`, let `L = t B t^-1` lie inside `B`, and let `E` be a finite non-abelian subgroup of `B` that commutes with
`L`. In a finite group this is impossible: `C(L) = t C(B) t^-1` has as many elements as `C(B)`, but it contains `C(B)` and also `E`, and `E` is not inside
`C(B)`. The same count works for dimensions of centralizers in matrices over any field. One may hope that the errors can be handled because `E` is a
finite non-abelian group inside `B`, so that everything that commutes with `B` gets multiplied by a whole matrix algebra. The example shows that this is
not enough.

## Statement

There is a finitely presented elementary amenable group `G` with such `B`, `t`, `L` and `E`, where `E` is the symmetric group on three points.
So `G` is sofic, and therefore weakly sofic, hyperlinear and linear sofic over every field. It is also MF.

## Attempts

- **What is dead.** Any argument for a group that cannot be imitated, with any of the usual rulers, that uses only: `B` finitely generated, `t B t^-1` inside
  `B`, a finite non-abelian group inside `B` that commutes with `t B t^-1`. Counting centralizers, with or without dimensions, is of this kind.
- **The exact step that breaks.** "Whatever almost commutes with the generators of `B` is near something that commutes with all of `B`." The
  count with errors needs a step of this kind, and nothing in the list above provides it. (We do not claim that it fails in every imitation of `G`.)
- **What would revive it.** A line that uses a non-amenable `B`. If `B` is amenable, then so is the ascending HNN extension, for the reason given in `gem-nonabelian-switch-seed-in-an-amenable-group-proof`.
- **Use it as a test.** Run a new argument on this group. If no line of the argument fails, the argument is wrong.
