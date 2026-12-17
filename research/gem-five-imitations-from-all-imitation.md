---
rg: 2
id: gem-five-imitations-from-all-imitation
kind: route
title: All five named imitations use compact groups with bi-invariant metrics, or give one that does
target: gem-one-group-defeats-five-imitations
requires: [gem-one-group-defeats-all-imitation, linear-sofic-implies-weakly-sofic-over-every-field]
---
Let `G` and `c != 1` be as in `gem-one-group-defeats-all-imitation`.

- *Weakly sofic, sofic.* If `G` were weakly sofic, there would be maps `f_n` to finite groups with bi-invariant metrics that respect more and more products up to errors tending to `0`, with `d_n(f_n(c), 1)` at least a fixed number. Replace `d_n` by the smaller of `d_n` and `2`, which is again a bi-invariant metric. A finite group is compact, so this contradicts the property of `c`. Sofic is the special case of the symmetric groups, where the distance is the share of points at which two permutations differ.
- *Hyperlinear, MF.* The same with the unitary groups `U(d)`. They are compact, and the distances `|u - v|` in the normalized Hilbert-Schmidt norm and in the operator norm are continuous, bi-invariant and at most `2`.
- *Linear sofic over some field.* Then `G` would be weakly sofic, by `linear-sofic-implies-weakly-sofic-over-every-field`.
