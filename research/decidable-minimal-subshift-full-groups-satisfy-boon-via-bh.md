---
rg: 2
id: decidable-minimal-subshift-full-groups-satisfy-boon-via-bh
kind: route
title: For a decidable language the full group is a countable group with decidable multiplication and equality
target: decidable-minimal-subshift-full-groups-satisfy-boone-higman
requires:
  - countable-decidable-groups-lie-in-b-a
---

An element of `[[T]]` is `x ↦ T^(n(x)) x` with `n(x)` read off a window `x[-r,r]`. So it is given by a finite table on
the words of length `2r+1` of the language. Since `X` is infinite and minimal, `T` acts freely, and `n` is determined
by the element. With a decidable language one can decide whether a table defines a bijection (injectivity and
surjectivity are conditions on words of bounded length), compute products of tables, and decide whether two tables
define the same map. So `[[T]]` is a countable group with solvable word problem for an enumeration of its elements.
The subgroup `[[T]]'` embeds with it. By `countable-decidable-groups-lie-in-b-a` it embeds in a finitely presented
simple group. ∎
