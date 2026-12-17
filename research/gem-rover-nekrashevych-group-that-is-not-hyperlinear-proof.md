---
rg: 2
id: gem-rover-nekrashevych-group-that-is-not-hyperlinear-proof
kind: route
title: The simple group glued from two copies of a wreath product, which is not hyperlinear, acts on infinite words by prefix changes and tree automorphisms, so it lies in the Röver-Nekrashevych group
target: gem-rover-nekrashevych-group-that-is-not-hyperlinear
requires:
  - tree-group-of-degree-ten-is-not-hyperlinear
  - three-marked-letters-are-not-amenable
  - rover-nekrashevych-finite-presentation-criteria
  - total-collapse-holds-for-every-matrix-ideal
  - brin-2v-maps-trivially-to-almost-tree-automorphisms
---
The complete proof is on the page `gem-rover-nekrashevych-group-that-is-not-hyperlinear`. The route rests on its sections "Second proof" and "The rest of the theorem":

1. The glued group `Gamma` of `tree-group-of-degree-ten-is-not-hyperlinear` is simple and not hyperlinear. The exchange of the words `0 u` and `u` turns the copy of `G` at the place `0` into the copy given by sections and permutation. This is the glueing rule of `Gamma`, so `Gamma` maps to the group of piecewise tree automorphisms of `|X| + 1` cones, injectively as it is simple, and this group embeds in `V_X(G)`.
2. `G` is contracting and perfect. So `V_X(G)` is finitely presented, and its commutator subgroup is simple, of index at most 2, and contains `Gamma`. A finitely generated simple group that is not hyperlinear is not MF.
3. Neretin's group contains the same copy of `Gamma`.
4. No copy of 2V: this is the cited theorem.

The section "First proof" is a second way for 82 or more marked letters. It uses `one-mirrored-cheap-copy-excludes-matrix-models` and `contracting-group-that-is-not-amenable` in place of `Gamma`. It is not needed for the theorem, but it shows the reason: cheap copies.
