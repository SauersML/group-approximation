---
rg: 2
id: one-street-colouring-makes-tree-lattices-sofic
kind: claim
title: "To prove that a lattice in a product of two trees is sofic it is enough to colour the horizontal edges of finite almost covers, if the lattice acts faithfully on the horizontal tree; this applies to every simple lattice"
distinct_from:
  almost-common-covers-transfer-soficity: that needs almost common covers with a product of two graphs, which means a colouring in both directions; this needs one direction only.
  free-kernel-tree-actions-embed-in-free-generalized-wreath: that reduces soficity to a set action of a quotient by a kernel that acts freely; this has no kernel to divide by and asks for finite pictures.
---

**Setting.** Let `d, e >= 3`, and let `X` be a finite connected square complex with universal cover `T_d x T_e`, whose group `Gamma = pi_1(X)` preserves the two factors. So each edge of `X` is horizontal or vertical. "Nowhere folded" and "right" are as in `almost-common-covers-transfer-soficity`.

**Definition.** Let `A` be a finite connected graph in which every vertex has degree `d`. `X` **almost carries `A` horizontally** if for every `eps > 0` there are a finite nonempty complex `Z`, a nowhere folded map `p : Z -> X` and a map `h : Z -> A` such that

- `h` sends horizontal edges to edges, contracts every vertical edge to a vertex, and is injective on the horizontal edge ends at each vertex;
- the two horizontal sides of each square, run through in the same direction, have the same image under `h`;
- at all vertices of `Z` except a share `eps`, `p` is right, and so `h` is bijective on the `d` horizontal edge ends.

"Almost carries `B` vertically" is defined in the same way for a graph `B` of degree `e`.

**In colours.** Take for `A` the graph with two vertices and `d` edges. Then `h` is a colouring of the vertices of `Z` with two colours that changes along horizontal edges and stays the same along vertical ones, and a colouring of the horizontal edges with `d` colours, such that different edges at a vertex have different colours and the
two horizontal sides of each square have the same colour. The two colours of the vertices come free, if one passes to a double cover of `Z`. So one has to find the colours of the horizontal edges only.

**Statement.**

1. `X` has almost common finite covers with `A x B` if and only if it almost carries `A` horizontally and `B` vertically.
2. Whether `X` almost carries `A` horizontally does not depend on `A`, only on `d`.
3. Suppose that `X` almost carries some `A` horizontally. Then there is a homomorphism from `Gamma` to a sofic group whose kernel acts trivially on `T_d`. In particular, if `Gamma` acts faithfully on `T_d`, then `Gamma` is sofic.

**For simple groups.** If `Gamma` is simple, it acts faithfully on both trees, because each kernel is a normal subgroup and is not the whole group. So one colouring, in the direction one likes, is enough to make `Gamma` sofic. For Radu's simple group with 20 squares this means 4 colours in one direction, or 5 in the other.

**What it does not say.** We do not know whether a colouring in one direction can be had without one in the other.

**Credit.** Item 1 is a remark of the agent `ga-actions` in this project (2026-12-16).
