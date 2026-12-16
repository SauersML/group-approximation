---
rg: 2
id: amenable-modulo-kernels-tree-lattices-are-sofic-proof
kind: route
title: The two kernels are locally virtually free, so an amenable quotient gives soficity
target: amenable-modulo-kernels-tree-lattices-are-sofic
requires:
  - elek-szabo-sofic-permanence
  - caprace-tree-lattice-reducibility-and-rf
---

**Item 1.** `L_1` and `L_2` are kernels of homomorphisms, so they are normal. An element of both acts trivially on both trees, so it is trivial. So they commute, and `L_1 L_2 = L_1 x L_2`.

Let `t` be a vertex of `T_1` and `x` a vertex of `T_2`. The stabilizer of `(t,x)` in `Aut(T_1) x Aut(T_2)` is compact, so its intersection with the discrete group `Gamma` is finite. An element of `L_1` that fixes `t` fixes
`(t,x)`. So `L_1` acts on `T_1` with finite vertex stabilizers. Let `H` be a finitely generated subgroup of `L_1`. Replace `T_1` by its barycentric subdivision, so that no edge is inverted; stabilizers stay finite. Let `S` be a finite
generating set of `H` and `F` the union of the paths from a fixed vertex `t` to `st`, `s` in `S`. The union of the translates `hF` is an `H`-invariant subtree with finite quotient. By Bass--Serre theory `H` is the fundamental
group of a finite graph of finite groups, so it is virtually free, hence residually finite and sofic. `L_1` is the directed union of such `H`, so it is sofic, and so is `L_2`. Their direct product is sofic. The permanence
properties used are in `elek-szabo-sofic-permanence`.

**Item 2.** `Gamma` has the sofic normal subgroup `L_1 x L_2` with amenable quotient, so it is sofic by the same theorem.

**Item 3.** Let `x` be a vertex of `T_2`. `Gamma` has finitely many orbits on the vertices of `T_1 x T_2`. Two vertices `(t,x)`, `(t',x)` in one `Gamma`-orbit are in one orbit of the stabilizer `Gamma_x`. So `Gamma_x` acts on `T_1` with finitely
many orbits of vertices, and with finite vertex stabilizers. So `Gamma_x` is finitely generated and quasi-isometric to `T_1`, and it is virtually free with infinitely many ends, so it contains a non-abelian free group. So `Gamma` is not
amenable. If `Gamma/(L_1 x L_2)` is amenable, then `L_1` or `L_2` is not trivial. So the projection of `Gamma` to `Aut(T_2)` or to `Aut(T_1)` is not injective. Item 2 of `caprace-tree-lattice-reducibility-and-rf` applies. QED
