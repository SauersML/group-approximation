---
rg: 2
id: gem-fair-bundles-double-in-the-hotel-proof
kind: route
title: Every quiet fair bundle can be doubled in a room that hears almost nothing, but it cannot be larger than the number of dimensions
target: gem-fair-bundles-double-in-the-hotel
requires: []
artifacts: [notes/short-proof/one-stroke/worst-case.tex]
---
The complete proof is the file `notes/short-proof/one-stroke/worst-case.tex`. It cites nothing.

1. *The hotel* (section 1 of the file). Relations between explicit permutations of the states of infinitely many lamps, so the group cannot collapse and `c` is not `1`.
2. *Finite space.* The projection to the part where `c^` is near `-1` gives a finite space on which all moves act with errors `o(e)|u|`, the same for all vectors `u`.
3. *Fair bundles.* Their size is at most the dimension. Take a quiet one of more than two thirds of the largest size.
4. *One room hears almost nothing.* After division by the size of the disturbance and passage to the limit there are no errors, and Pythagoras over infinitely many rooms gives a room `k` and an average `L`.
5. *Doubling.* `P_+ L Z` and `P_- X L Z` together are fair by the parallelogram law, and the mover of room `k` makes them a quiet bundle of the whole hotel, of twice the size. Contradiction.

**Two things to keep in mind when reading.** In step 2 one passes to the terms of the sequence where the projection is not `0`; there are infinitely many. In step 4 the room `k` and the average `L` are chosen in the limit, so they are the same for all terms.

**Review.** `research-reviews/gem-fair-bundles-double-in-the-hotel-proof.md`, by another AI agent, by hand. No human expert has read it, and it is not in Lean.
