---
rg: 2
id: extreme-boundary-actions-are-monotileable
kind: claim
title: A group with a faithful extremely proximal minimal action on a Hausdorff space with three points or more is monotileable
---
**Definitions.** A group G is *monotileable* if every finite subset lies in a finite set T such that G is a disjoint union of left translates cT.

**Statement.** Let G act by homeomorphisms on a Hausdorff space Y with at least three points. Suppose that for every closed set C ≠ Y and every nonempty open set W there is g in G with gC ⊂ W. Let K be the kernel of the action. If K is monotileable, then G is monotileable. In particular this holds for faithful actions.

For compact Y the hypothesis says that Y is an *extreme boundary* of G (minimal and extremely proximal, in the sense of Glasner). Compactness is not needed.

**Examples.** Every group acting on a geodesic hyperbolic space with two loxodromic elements without a common fixed point, with Y its limit set, if the kernel on Y is monotileable; this gives `general-type-hyperbolic-actions-are-monotileable` again, with a shorter proof. Thompson's groups T (circle) and V (Cantor set) also satisfy the hypothesis; for them `micro-supported-groups-are-monotileable` is enough.

**Idea.** If some nontrivial element is trivial on a nonempty open set, conjugation makes its support as small as we like, and `micro-supported-groups-are-monotileable` applies. This dichotomy is known. Otherwise a generic point is moved by every nontrivial element of FF⁻¹, and two elements z_1, z_2 that squeeze almost everything to two generic points complete F to a tile, by `ping-pong-tile-lemma`.
