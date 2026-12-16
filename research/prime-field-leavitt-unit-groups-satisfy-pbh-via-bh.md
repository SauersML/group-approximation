---
rg: 2
id: prime-field-leavitt-unit-groups-satisfy-pbh-via-bh
kind: route
title: The unit group of the Leavitt algebra is a countable group with decidable multiplication and equality
target: prime-field-leavitt-unit-groups-satisfy-pbh
requires:
  - countable-decidable-groups-lie-in-b-a
---

The algebra `L_(F_p)(1,2)` is countable and has computable normal forms. So one can list the pairs `(x,y)` with `xy =
yx = 1`. This lists the units, and products and equality of units are computable. So the unit group is countable with
solvable word problem. By `countable-decidable-groups-lie-in-b-a` it lies in `B_A`, and it embeds in a finitely
presented simple group. ∎
