---
rg: 2
id: tilings-differing-in-a-strip-give-z2
kind: claim
title: If any two adjacent sides determine the tile and two tilings of the plane differ exactly in a strip, the square complex of the tiles has Z^2 in its group
---

Let `T` be a finite set of Wang tiles: unit squares with coloured sides, placed without rotation, where touching sides must have equal colours. Suppose that any two adjacent sides determine the tile (`T` is *strongly deterministic*). Let `X_T` be the square complex with one oriented edge for each colour of a horizontal side,
one for each colour of a vertical side, and one square for each tile. (If `X_T` is not connected, take the component in question.)

**Theorem.**

1. `X_T` is locally CAT(0), and every tiling of the plane by `T` gives a flat in the universal cover of `X_T`.
2. Suppose two different tilings by `T` agree outside a vertical strip of finite width, or outside a horizontal one. Then `pi_1(X_T)` contains `Z^2`.

So if `T` admits a tiling and `pi_1(X_T)` has no `Z^2`, two tilings that agree on both sides of a strip are equal. The periodic flat in part 2 need not be a tiling by `T`: it contains mirror images of tiles. An aperiodic `T` where this happens is in `aperiodic-deterministic-tiles-with-a-torus`.
