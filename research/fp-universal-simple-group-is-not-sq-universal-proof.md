---
rg: 2
id: fp-universal-simple-group-is-not-sq-universal-proof
kind: route
title: Embed the direct sum of the class in a countable simple group and count finitely generated subgroups
target: fp-universal-simple-group-is-not-sq-universal
requires:
  - countable-group-embeds-in-two-generator-simple-group
---

**1. The group.** Choose one group from each isomorphism type in `P`: `P_1, P_2, ...`, finitely or countably many. Each is countable, so their direct sum `D` is countable. By `countable-group-embeds-in-two-generator-simple-group` there is a two-generator simple group `S` that contains `D`. So `S` contains a copy of every group in `P`.

**2. `S` is SQ-universal for `P`.** `S` is a quotient of itself, and every group in `P` is isomorphic to a subgroup of it.

**3. `S` is not SQ-universal.** The only quotients of `S` are, up to isomorphism, `S` and the trivial group. So if every countable group embedded in a quotient of `S`, then every two-generator group would be isomorphic to a subgroup of `S`. But `S` is countable, so it has only countably many pairs of elements and only countably many two-generator subgroups. There are uncountably many two-generator groups up to isomorphism (B. H. Neumann, *Some remarks on infinite groups*, J. London Math. Soc. 12 (1937), 120-127). So some two-generator group does not embed in any quotient of `S`.

**4. Finitely presented groups.** A finite presentation is a finite text over a countable alphabet. So there are only countably many finitely presented groups up to isomorphism, and each of them is countable. Take for `P` the class of all of them. The class `W` of the finitely presented groups with soluble word problem is a part of `P`, so `S` is SQ-universal for `W`. ∎
