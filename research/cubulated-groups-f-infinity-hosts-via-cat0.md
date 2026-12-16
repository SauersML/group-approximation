---
rg: 2
id: cubulated-groups-f-infinity-hosts-via-cat0
kind: route
title: These groups are CAT(0) groups, so their word problem is solvable
target: cubulated-groups-embed-in-f-infinity-simple-groups
requires:
  - decidable-groups-embed-in-f-infinity-simple-groups
---

The cube complex is finite dimensional and locally finite, since the action is proper and cocompact, so it is a proper CAT(0)
space on which the group acts properly and cocompactly by isometries.

A group acting properly and cocompactly by isometries on a CAT(0) space is finitely presented with solvable word problem
(Bridson--Haefliger, *Metric spaces of non-positive curvature*, Chapter III.Γ, Section 1).
By a theorem of OpenAI (`decidable-groups-embed-in-f-infinity-simple-groups`) it embeds in an infinite simple group of type `F_∞`. A group that contains a group with solvable word problem as a subgroup of finite index has solvable word problem too. So item 2 follows in the same way, and item 3 follows from items 1 and 2. ∎

This is a second proof, from the word problem alone. It gives no explicit host. The direct proof of this repository, with its host, stays on the page of the claim.
