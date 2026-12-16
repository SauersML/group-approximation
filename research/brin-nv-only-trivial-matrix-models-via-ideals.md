---
rg: 2
id: brin-nv-only-trivial-matrix-models-via-ideals
kind: route
title: "Both kinds of quotient are bounded matrix products modulo a proper star ideal"
target: brin-groups-nv-have-only-trivial-matrix-models
requires: [brin-2v-trivial-maps-to-matrix-ideal-quotients, brin-thompson-nv-embeds-in-mv, brin-groups-nv-are-fp-and-simple]
---

Let `f` be a homomorphism from `nV`, `n >= 2`, to the unitary group of a tracial matrix ultraproduct or of `prod_k M_(d_k) / (+)_k M_(d_k)`. Both algebras are of the form `A/J`, `A` the bounded families of matrices and `J` a proper two-sided `*`-ideal: the families that are null along the ultrafilter in normalized Hilbert--Schmidt
norm, and the sequences whose operator norm tends to `0`. Both are ideals, since `||x y||` and `||x y||_2` are at most `||x|| ||y||` and `||x|| ||y||_2`, and likewise on the other side; both are proper, since `1` has norm `1` in every coordinate. By `brin-thompson-nv-embeds-in-mv`, `nV` contains a copy of `2V`, and `f` is trivial on it by `brin-2v-trivial-maps-to-matrix-ideal-quotients`. `nV` is simple (`brin-groups-nv-are-fp-and-simple`), so `f` is trivial. `nV` is not trivial, so no such `f` is injective;
sofic groups are hyperlinear. QED

This uses neither `brin-2v-tracial-collapse` nor `brin-thompson-2v-is-not-mf`.
