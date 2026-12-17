---
rg: 2
id: no-map-of-s3-expands-lines-across-a-c1-plane-field
kind: claim
title: "No C^2 diffeomorphism of the three-sphere stretches a line field everywhere and leaves a C^1 plane field across it invariant"
---

**In plain words.** One way to build a flow without closed orbits is self-similarity: a map that carries orbits to orbits and makes all of them longer. A closed orbit could then be shrunk again and again by the inverse map, which is impossible. On other spaces the horocycle flows are of this kind. On the three-dimensional sphere it fails, at least if the map also keeps a smooth enough field of planes across the orbits.

**Proposition.** There is no `C^2` diffeomorphism `h` of `S^3` with a continuous splitting `E^u + E^cs` of the tangent bundle that `h` leaves invariant, where `E^u` is a line field that `h` expands uniformly and `E^cs` is a plane field of class `C^1`.

*Expands uniformly* means: there are `c > 0` and `q > 1` such that `h^k` stretches every vector of `E^u` at least by the factor `c q^k`. It is not assumed that `E^u` dominates `E^cs`, or that `E^u` has only one curve through each point.

**What it leaves open.** Maps that are only continuous, and plane fields that are only Hölder continuous. See Attempt 9 on `three-sphere-has-a-minimal-flow`.

**What it uses.** The theorem of S. Novikov, for foliations of class `C^1` due to V. Solodov, that a foliation of the three-sphere by surfaces has a Reeb component. *(Quoted from memory; the exact class of smoothness is the point the author is least sure of.)* The argument with the Reeb component is the usual one when a foliation along `E^cs` is given; L. Diaz, E. Pujals and R. Ures use this circle of ideas (Acta Math. 183, 1999; from memory). That the map itself makes the plane field integrable may well be known.

**Status.** Proved by hand by an AI agent on 17 December 2026, read step by step by another one. No human expert has read it. The search for earlier work is not finished; we do not call this new.
