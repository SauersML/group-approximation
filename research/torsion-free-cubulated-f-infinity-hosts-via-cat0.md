---
rg: 2
id: torsion-free-cubulated-f-infinity-hosts-via-cat0
kind: route
title: These groups are CAT(0) groups, so their word problem is solvable
target: torsion-free-cubulated-groups-embed-in-f-infinity-simple-groups
requires:
  - decidable-groups-embed-in-f-infinity-simple-groups
---

In item 1 the action is free, so cell stabilizers are finite. With cocompactness the complex is finite dimensional and locally
finite and the action is proper. In item 2 the action is proper by assumption. So it is a proper CAT(0)
space on which the group acts properly and cocompactly by isometries.

A group acting properly and cocompactly by isometries on a CAT(0) space is finitely presented with solvable word problem
(Bridson--Haefliger, *Metric spaces of non-positive curvature*, Chapter III.Γ, Section 1).
By a theorem of OpenAI (`decidable-groups-embed-in-f-infinity-simple-groups`) it embeds in an infinite simple group of type `F_∞`. This proves both items. ∎

This is a second proof, from the word problem alone. It gives no explicit host. The direct proof of this repository, with its host, stays on the page of the claim.
