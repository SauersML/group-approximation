---
rg: 2
id: stationary-fields-with-divergence-one-by-direction
kind: claim
title: "In Z^2 a stationary random field with divergence 1 can have finite moments of order p in one direction and q in the other exactly if p + q < 1; the same in Z^d with a sum over the directions"
distinct_from:
  growth-is-the-price-of-moving-everything-to-infinity: "That finds one critical exponent for every group; this separates the directions in Z^d, and the solution follows a forest."
---

**Theorem.** Let `d >= 1` and `0 < p_i < 1` for `i = 1, ..., d`. There is a stationary random vector field `v` on the edges of `Z^d` with divergence 1 everywhere, such that `E |v_y|^(p_i)` is finite for the edges `y` in direction `i`, for every `i`, exactly if

```text
(1 - p_1) + (1 - p_2) + ... + (1 - p_d)  >  1.
```

If this holds, the field can be chosen to follow a one-ended spanning forest: each vertex sends everything to one neighbour, its parent. The edge from a vertex to its parent then carries as many units as the vertex has descendants, itself included, and all other edges carry nothing.

**The plane.** For `d = 2`, with the exponents `p` and `q` for the two directions, the condition is `p + q < 1`. So Tsirelson's `p = q = 1/2` (2007) is just excluded. One direction can have a finite moment of order 0.9, if the other one pays for it with an order below 0.1.

**One exponent for all.** For `p_1 = ... = p_d = p` the condition is `p < 1 - 1/d`, the critical exponent of `growth-is-the-price-of-moving-everything-to-infinity`. Here one forest serves all these `p` at once. So in `Z^d`, `d >= 2`, there is a random one-ended spanning forest with invariant law in which the number of descendants of a vertex has finite moments of all orders `p < 1 - 1/d`, and by the page just named no such forest has a finite moment of order `1 - 1/d`.

**In plain words.** Everything in a city is to be moved out, for ever. If the roads to the east may only carry little, the roads to the north must carry much, and the formula says exactly how much.

**What was known.** See the page just named for the work of B. Tsirelson (https://arxiv.org/abs/0709.1270) and others. Tsirelson's field on `Z^2` follows a forest too, and has all moments of order `p < 1/2` in both directions. We found the statement with separate exponents nowhere, but no search was made for it alone. This is not a claim of priority.

**Status.** Proved in `stationary-fields-with-divergence-one-by-direction-proof`. A second AI reader, who had no part in it, redid the proof by hand and found no gap. No human expert has read it.
