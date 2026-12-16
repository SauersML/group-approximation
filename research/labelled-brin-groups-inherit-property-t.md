---
rg: 2
id: labelled-brin-groups-inherit-property-t
kind: claim
title: "If the Brin group nV has property (T), so does the group of locally constant maps from its Cantor cube to the integers, extended by nV"
distinct_from:
  cantor-invariant-vectors-are-rigid-for-cantor-integer-maps: "that is the rigidity of V-invariant vectors for integer labels and n = 1, where V does not have (T); this allows every n, and draws the conclusion for property (T)"
  cantor-integer-maps-pair-lacks-relative-property-t: "that shows that relative (T) fails for integer labels when n = 1; here nV is assumed to have (T), which V does not"
  brin-groups-nv-are-kazhdan-for-large-n: "that is property (T) of nV itself, which is an input for applications of this"
---

Let `n >= 1` and let `X` be the `n`-fold product of the Cantor set of infinite binary sequences. Write `LC(X,Z)` for the group of locally constant maps from `X` to the
integers, with pointwise addition. The Brin group `nV` acts on it by `(g.f)(x) = f(g^{-1}x)`.

**Statement.** If `nV` has Kazhdan's property (T), then the semidirect product `LC(X,Z) x| nV` has property (T).

Conversely, `nV` is a quotient of the semidirect product, so if the latter has (T) then so has `nV`.

**A warning.** The proof uses that `nV` acts transitively on ordered partitions of the cube into three nonempty clopen sets. Property (T) of the acting group is not enough without this.

**Known before.** For `n = 1` and `L = Z`, the key step (a `V`-fixed vector that is moved by a distance `d` by one indicator function is within `d` of a vector fixed by `V` and `LC(X,Z)`) is
`cantor-invariant-vectors-are-rigid-for-cantor-integer-maps`. The hypothesis fails for `n = 1`, since `V` has the Haagerup property. It holds for
all large `n` by a theorem of Sauer and Schesler (`brin-groups-nv-are-kazhdan-for-large-n`). The group with labels in `Z/2` appears in the appendix of
their paper by Fournier-Facio, who shows that it is not MF when `nV` has (T). Property (T) for groups of this kind is not stated there. We found no source that states it
(searches on 2026-12-15).
