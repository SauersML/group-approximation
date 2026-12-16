---
rg: 2
id: irrational-triangle-billiards-are-weakly-mixing
kind: claim
title: The billiard flow in every triangle with an angle that is an irrational multiple of pi is weakly mixing (OpenAI)
distinct_from:
  irrational-triangle-billiards-are-ergodic: that is ergodicity, from an earlier paper of OpenAI (25 September 2026); this is the stronger statement of weak mixing.
---

**ESTABLISHED (literature import)** by `irrational-triangle-billiards-are-weakly-mixing-citation`. The result is OpenAI's, not ours.

Let `Q` be a nondegenerate Euclidean triangle in which at least one angle is not a rational multiple of `pi`. Then the billiard flow with unit speed on
positions and directions is weakly mixing for the normalized Liouville measure: the product of the flow with itself is ergodic. In particular the flow is ergodic.

**What it gives us.**

- A clean dichotomy with a group behind it. The reflections in the sides generate a group of directions in `O(2)`. If all angles are rational this group is finite
  and the flow is not ergodic, because nonconstant functions of the direction that are invariant under the group are invariant under the flow. If the group is infinite, the flow is weakly mixing.
- A statement for every triangle of the class, not for almost every one. So it can be used for one given triangle.

**What it does not say.** It does not say that the flow is mixing, and nothing about periodic trajectories or about polygons with more than three sides.

Source: OpenAI, *Weak mixing of triangular billiards with an irrational angle*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026
