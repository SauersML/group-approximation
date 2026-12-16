---
rg: 2
id: type-transitive-vertex-free-a2-groups-via-cat0
kind: route
title: These groups are CAT(0) groups, so their word problem is solvable
target: type-transitive-vertex-free-a2-groups-embed-in-fp-simple-groups
requires:
  - decidable-groups-embed-in-f-infinity-simple-groups
---

A locally finite Euclidean building is a proper CAT(0) space. `Γ` acts freely on the vertices, so cell stabilizers are finite,
and there are finitely many orbits of vertices, so the action is proper and cocompact.

A group acting properly and cocompactly by isometries on a CAT(0) space is finitely presented with solvable word problem
(Bridson--Haefliger, *Metric spaces of non-positive curvature*, Chapter III.Γ, Section 1).
By a theorem of OpenAI (`decidable-groups-embed-in-f-infinity-simple-groups`) it embeds in an infinite simple group of type `F_∞`. ∎

This is a second proof, from the word problem alone. It gives no explicit host. The direct proof of this repository, with its host, stays on the page of the claim.
