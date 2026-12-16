---
rg: 2
id: monod-h-z-not-amenable-from-thompson-f
kind: route
title: "H(Z) contains Thompson's group F"
target: monod-group-h-z-is-not-amenable
requires:
  - thompson-f-is-not-amenable
  - monod-h-z-is-amenable-iff-thompson-f-is
---

By part 1 of `monod-h-z-is-amenable-iff-thompson-f-is` the group `H(Z)` has a subgroup isomorphic to `F`. Subgroups of amenable discrete groups are amenable, and `F` is not amenable by
`thompson-f-is-not-amenable`. So `H(Z)` is not amenable.
