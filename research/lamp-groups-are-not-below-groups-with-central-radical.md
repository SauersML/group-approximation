---
rg: 2
id: lamp-groups-are-not-below-groups-with-central-radical
kind: claim
title: No Kun-Thom lamp group can be imitated by a central extension of a sofic group
distinct_from:
  sofic-radical-does-not-determine-the-imitation-degree: that excludes one group of labels, a sum of copies of a hyperbolic group; this excludes all labels with central radical.
  lamp-degrees-are-ordered-by-divisibility: that compares lamp groups with each other by the orders of the lamps; this compares them with groups of another kind, where the orders do not help.
---

Notation as in `imitation-order-carries-the-sofic-radical` and `lamp-degrees-are-ordered-by-divisibility`.

**Theorem** (given the theorems of Kun and Thom). Let `A` be a nontrivial countable abelian group and `H` a group whose sofic radical `Rad(H)` is contained in the centre of `H`. Then `W_A` is not below `H`.

These groups `H` are exactly the central extensions of sofic groups. If `H/Z` is sofic with `Z` central, then `Rad(H)` is contained in `Z`. Conversely `H/Rad(H)` is sofic.

**Example.** No `W_A` is below any of the groups `E_g` and `E_(g,m)` of `symplectic-covers-are-ordered-by-divisibility`, for all `g` and `m`, since they are central extensions of `Sp(2g,Z)`. For `m = 4` and `g >= 5` the radical has order `2` (given Thom's preprint, see there), and every quasi-identity of it holds in the radical of `W_(Z/2)`; so the radicals alone do not show this.

**Consequence for `nonsofic-group-strictly-below-binary-lamps`.** A nonsofic group with central sofic radical that lies below `W_(Z/2)` would lie strictly below it. But there is none: by `below-lamp-groups-the-radical-has-no-finite-classes` such a group is not below `W_(Z/2)` either. So the two kinds of groups can never be compared.

**Meaning.** A label in the radical of `H` that is central cannot be changed by moving to another point. So it is an honest function on the points, and the theorem of Kun and Thom applies to it as in the case without labels.
