---
rg: 2
id: aperiodic-deterministic-tiles-with-a-torus
kind: claim
title: An aperiodic set of 408 Wang tiles, each determined by any two adjacent sides, whose square complex contains a flat torus made of 4 squares
artifacts:
  - research/artifacts/tree-lattices/aperiodic_tiles_with_torus.py
  - research/artifacts/tree-lattices/torus-of-four-tiles.svg
---

**Theorem.** There is an explicit set `T` of 408 Wang tiles such that

1. any two adjacent sides determine the tile;
2. `T` tiles the plane, and no tiling by `T` has a nonzero period;
3. the square complex `X_T` (one edge per colour, one square per tile) is connected and locally CAT(0), its universal cover contains flats, and `pi_1(X_T)` contains `Z^2`: there is a torus of 4 squares, 2 of them mirrored, that maps to `X_T` by a local isometry.

**Why it matters.** Kari and Papasoglu (*Deterministic aperiodic tile sets*, Geom. Funct. Anal. 9 (1999)) constructed an aperiodic set with property 1. According to its zbMATH review they relate it to Gromov's question whether a group acting cocompactly on a CAT(0) polyhedron that is not hyperbolic contains `Z^2`: the square complex of such a set has flats, and none of the flats that are tilings by `T` is periodic.
But a flat of the complex may also use mirror images of tiles, and the example shows that this can bring `Z^2` back. So the open case `flat-closing-in-dimension-two` needs more than an aperiodic deterministic set. We found no earlier statement of this, and did not check the sets in the literature (Kari--Papasoglu; Le Gloannec--Ollinger, https://hal.science/hal-00661887). They
use signals along the lines of a hierarchy in a similar way.

**Picture.** The torus is drawn in `research/artifacts/tree-lattices/torus-of-four-tiles.svg`.

**Where the torus comes from.** A tiling by `T` is a hierarchy of square loops of size `2^n`. If a vertical line belongs to no finite level, the column on it can carry a signal that is constant and invisible from both sides. Two values of the signal give two tilings that differ in one column only, and `tilings-differing-in-a-strip-give-z2` applies.
