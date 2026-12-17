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

**Remark (without Schupp's theorem).** If one does not ask for two generators, a countable simple group that contains a given countable group `D != 1` can be written down directly (this is the method of G. Higman, B. H. Neumann and H. Neumann, 1949).

- Put `U_0 = D`. Given `U_i`, form the free product `V_i = U_i * <x_i>` with `x_i` of infinite order. For every pair of elements of `V_i` of the same order add a letter that conjugates one to the other. This is an HNN extension with countably many letters. So it is countable and contains `V_i`. Call it `U_(i+1)`, and let `U` be the union of all `U_i`.
- In `U` any two elements of the same order are conjugate.
- Let `N != 1` be a normal subgroup of `U`, and `1 != a in N`, say `a in U_i`. Then `a x_i a^-1 x_i^-1` is in `N`. It is cyclically reduced of length 4 in `V_i`, so it has infinite order. Hence `N` contains all elements of infinite order.
- Let `1 != g in U`, say `g in U_i`. Then `g = (g x_i)(x_i^-1)`, and both factors have infinite order. So `g in N`. Hence `N = U`, and `U` is simple.

With this group in place of `S`, steps 2 to 4 hold word for word.
