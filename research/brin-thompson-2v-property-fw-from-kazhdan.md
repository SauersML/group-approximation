---
rg: 2
id: brin-thompson-2v-property-fw-from-kazhdan
kind: route
title: "Property (T) implies property FW"
target: brin-thompson-2v-has-property-fw
requires:
  - brin-2v-has-kazhdan-t
---

Let a group `G` with property (T) act on a set `X`, and let `A` be a subset with `gA` and `A` differing by finitely many points for every `g`. Then `b(g) = 1_(gA) - 1_A` is a cocycle for the
permutation representation on `l^2(X)`, and `||b(g)||^2` is the number of points in which `gA` and `A` differ. Cocycles of a group with property (T) in unitary representations are bounded (Delorme), so this number is
bounded. Apply this to `2V` (`brin-2v-has-kazhdan-t`).

The statement about CAT(0) cube complexes is equivalent (Cornulier). Sauer and Schesler, arXiv:2610.09524v2, announce property FW for all `nV`, `n >= 2`, as forthcoming work, without using property (T).
