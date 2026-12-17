---
rg: 2
id: gem-groups-that-house-themselves-proof
kind: route
title: Put a copy of the group in each of the places o, 0, 1, 2, ..., glue a dihedral group to place 0 as a switch, and let involutions exchange the places
target: gem-groups-that-house-themselves
requires: [gem-cheap-copies-and-a-hidden-switch]
---
The complete proof is the text `research/artifacts/drafts-1217/gem-groups-that-house-themselves-draft.md`. Its steps:

1. `K` is the group of all sequences in `A` on the places `o, 0, 1, 2, ...` that are constant from some place on. `K = A' x A^oo` lies in `A' x A`, because `A` houses itself. There an involution `sigma` exchanges the factors.
2. `K` is also `A_0 x B`, where `B` belongs to the places other than `0`. To `A_0` and a new central element `c` of order 2 one glues the dihedral group of order 8 along `<z_0, c>`. It contains `x` with `z_0 x = c x z_0`. Involutions `p_k` exchange the places `o` and `k` in `B` and leave the rest alone.
3. The amalgamated product `G` of these two groups along `K x <c>` contains both, so `c != 1`, and `c` is central.
4. In `G` the three hypotheses of `gem-cheap-copies-and-a-hidden-switch` hold. *Rooms:* `s_k = p_k sigma s sigma p_k`, and what happens at different places commutes. *Hidden switch:* step 2. *Cheap copies:* `s_+` is in `A`, so it is a product of a fixed number of generators, while there are infinitely many rooms.
5. So `c` tends to `1` in every imitation of `G`.
