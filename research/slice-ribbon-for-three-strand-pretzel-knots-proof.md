---
rg: 2
id: slice-ribbon-for-three-strand-pretzel-knots-proof
kind: route
title: The two residue classes left open by Kim-Lee-Song contain no slice knots
target: slice-ribbon-for-three-strand-pretzel-knots
requires:
  - pretzel-slice-ribbon-outside-two-residue-classes
  - exceptional-pretzel-knots-fail-fox-milnor
---

Ribbon knots are slice. For the converse let `K` be a slice three-strand pretzel knot.

1. If `K` is not `P_a = P(a, -a-2, -(a+1)^2/2)` or its mirror image with `a >= 3` odd and
   `a = 1` or `97 (mod 120)`, then `K` is ribbon by
   `pretzel-slice-ribbon-outside-two-residue-classes`.
2. Otherwise `a = 1 (mod 4)`, because `1` and `97` are both `1 (mod 4)` and `4` divides `120`. By
   `exceptional-pretzel-knots-fail-fox-milnor`, neither `P_a` nor its mirror image is slice. So
   this case does not occur. QED
