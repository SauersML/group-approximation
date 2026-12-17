---
rg: 2
id: minimal-flow-with-invariant-planes-aspherical-proof
kind: route
title: "A foliation near the invariant plane field has a compact leaf unless the manifold is aspherical, and this leaf is pressed onto a compact invariant surface"
target: minimal-flow-with-invariant-planes-aspherical
requires: []
---

References are on the claim page.

**The theorem of Massoni that is used.** Let `M'` be a closed connected oriented three-manifold, `X` a smooth vector field on it, and `E` a continuous co-oriented plane field that contains `X` and is invariant under its flow. Suppose that `X` has no zeros and no closed orbits. Then for every `e > 0` there are a foliation `F` of class `C^0` with `C^1` leaves, whose tangent planes are `e`-close to `E`, and a continuous map `h : M' -> M'`, `e`-close to the identity, such that `h` restricted to each leaf of `F` is a `C^1` immersion tangent to `E`.

*(His Theorem 2.10 allows zeros and closed orbits. It asks that the pair is "admissible", which only restricts the zeros and the orbits that join them, and that there is no "disk of tangency", that is, no immersed disk tangent to `E` whose edge runs along a closed orbit. Without zeros and closed orbits both hold.)*

## Step 1. A finite cover

A zero of `X`, or a closed orbit, would be a closed invariant set that is neither empty nor everything. So `X` has neither.

Let `M' -> M` be a connected finite cover on which the tangent bundle is oriented and the lift `E'` of `E` is co-oriented. (At most four sheets are needed.) The lift `X'` of `X` is smooth, `E'` contains it and is invariant, and `X'` has no zeros and no closed orbits either, because the image of a closed orbit would be one. `M'` is aspherical exactly if `M` is. Take `F` and `h` on `M'` as above.

## Step 2. `F` has no compact leaf

Let `L` be a compact leaf, and `g : L -> M` the map `h` followed by the covering map. It is a `C^1` immersion tangent to `E`. Since `X` lies in `E`, there is a continuous vector field `Y` on `L` that `dg` sends to `X`. Integral curves of `Y` exist through every point of `L` (Peano) and for all times, since `L` is compact. The map `g` sends them to integral curves of `X`, and these are unique. So `g(L)` contains with each point its whole orbit.

Thus `g(L)` is compact, not empty and invariant. It has measure 0, because it is the image of a compact surface under a `C^1` map. So it is not all of `M`, and the orbits in it are not dense. Contradiction.

## Step 3. So `M'` is aspherical

`F` has no compact leaf. In particular it has no Reeb component, since the edge of one is a compact leaf, and no leaf is a sphere or a projective plane. By Novikov's theorem the leaves of the lift of `F` to the universal cover of `M'` are planes, the fundamental group is infinite, and every map of the two-sphere into `M'` can be contracted. A closed three-manifold with these two properties is aspherical: its universal cover is not compact, so all its homology in positive degrees vanishes, and it is contractible by the theorems of Hurewicz and Whitehead. QED

**For the three-sphere** only the simplest part of Step 3 is needed: every foliation of the three-sphere by surfaces has a compact leaf.

**The remark on line fields.** Continuous plane fields that contain `X` are the same as continuous fields of lines in the normal bundle `TM/RX`, and one is invariant exactly if the other is. A dominated splitting of the normal bundle consists of two such line fields.
