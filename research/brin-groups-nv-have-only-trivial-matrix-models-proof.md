---
rg: 2
id: brin-groups-nv-have-only-trivial-matrix-models-proof
kind: route
title: "A homomorphism from the simple group nV that is trivial on a copy of 2V is trivial"
target: brin-groups-nv-have-only-trivial-matrix-models
requires: [brin-2v-is-fp-simple-with-trivial-tracial-models, brin-thompson-2v-is-not-mf, brin-thompson-nv-embeds-in-mv, brin-groups-nv-are-fp-and-simple]
---

By `brin-thompson-nv-embeds-in-mv`, `nV` contains a copy of `2V`, for every `n >= 2`. Let `f` be a homomorphism as in the statement. It is trivial on this copy, by `brin-2v-is-fp-simple-with-trivial-tracial-models` in the tracial case and by `brin-thompson-2v-is-not-mf` in the case of a norm corona. So its kernel is a
nontrivial normal subgroup of `nV`. `nV` is simple (`brin-groups-nv-are-fp-and-simple`), so `f` is trivial. `nV` is not trivial, so no such `f` is injective; sofic groups are hyperlinear. QED
