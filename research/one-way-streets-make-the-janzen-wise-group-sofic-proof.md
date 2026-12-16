---
rg: 2
id: one-way-streets-make-the-janzen-wise-group-sofic-proof
kind: route
title: The streets have two colours already, a sign directs them, and the group acts faithfully on the vertical tree
target: one-way-streets-make-the-janzen-wise-group-sofic
requires:
  - one-street-colouring-makes-tree-lattices-sofic
  - burger-mozes-infinitely-transitive-tree-groups
  - caprace-tree-lattice-reducibility-and-rf
---

Let `X` be the square complex with one vertex, horizontal loops `a, b`, vertical loops `x, y` and the four relators as squares. `Gamma` acts on `T_A x T_X`, where `T_A` is the horizontal tree (Cayley graph of the free group on `a, b`) and `T_X` the vertical one. Both have degree 4.

**Step 1: what happens to the vertical names when one crosses a horizontal edge.** The relators give

```text
a x = y^-1 a^-1,     a y^-1 = x b,     b x = y b,     b y^-1 = x a^-1.
```

Read `a x = y^-1 a^-1` as a square at `v`: the vertical edge `y^-1` at `v` is parallel to the vertical edge `x` at `va`. So:

- crossing `a`: `y^-1` becomes `x`, and `x` becomes `y^-1`;
- crossing `b`: `y` becomes `x`, and `x` becomes `y^-1`.

The inverse names change to the inverse names, since the other end of the same edge or street is meant; the four relators read from the other corners say the same.

**Step 2: streets.** At each vertex the vertical edge ends come in two pairs, `x, x^-1` and `y, y^-1`. By step 1 crossing a horizontal edge sends pairs to pairs. So `T_X` is a union of lines (*streets*), two through each vertex, and `Gamma` preserves this. Crossing `a` or `b` exchanges the names of the two streets. As each relator contains an even
number of letters `a^(+-1), b^(+-1)`, there is a homomorphism `Gamma -> Z/2` with `a, b -> 1`, `x, y -> 0`. If one corrects the name of a street by this parity, one gets a colouring of the streets with two colours that does not change when one walks horizontally; at each vertex the two streets have different colours.

**Step 3: directions.** Let every street be one-way, with parallel streets directed in the same way. Let `s(v) = 1` if the street `x` at `v` is directed along `x`, and `t(v) = 1` if the street `y` at `v` is directed along `y^-1`; otherwise the value is `-1`. Along a street: `s(vx) = s(v)`, `t(vy) = t(v)`. By step 1:

```text
crossing a:   s(va) = t(v),     t(va) = s(v);          crossing b:   s(vb) = -t(v),     t(vb) = s(v).
```

Put `t(v) = s(va)`. What is left are the five sign rules: `s(vx) = s(v)`; `s(vya) = s(va)`; `s(va^2) = s(v)`; `s(vb) = -s(va)`; `s(vba) = s(v)`. Conversely, these rules for `s` give all six equations for `s` and `t`.

Two of the five follow from the others and the relators. As `b = x a^-1 y`, we get `s(vba) = s(v x a^-1 y a) = s(v x a^-1 a) = s(v)`. As `a = x b y`, we get `s(va^2) = s(v x b y a) = s(v x b a) = s(v)`. So if the seven rules of the claim hold at all but a small share of the points, then the four relators and all five sign rules hold at all but a small share
of the points, with a constant factor.

**Step 4: from data to a vertical structure.** Let `V`, `a,b,x,y`, `s` be data for which the four relators and the five sign rules hold except at a small share of the points. Let `Z` be the complex with vertex set `V x {0,1}`, edges from `(v,i)` to `(va,i+1)`, `(vb,i+1)`, `(vx,i)`, `(vy,i)`, and one square for each closed lift of the boundary of a square of `X`. The map `Z -> X` is nowhere
folded, and right at `(v,i)` if the relators, read from all their letters, fix `v`. Let `B` be the graph with one vertex and two loops `1, 2`. Send the edge `(v,i) -> (vx,i)` to the loop `1` if `i = 0` and to the loop `2` if `i = 1`, in the positive direction if `s(v) = 1` and in the negative direction if `s(v) = -1`. Send the edge `(v,i) -> (vy,i)`
to the other loop, in the negative direction if `s(va) = 1` and in the positive direction if `s(va) = -1`. Contract the horizontal edges. Remove from `Z` the vertices `(v,i)` for which a rule fails at `v` or at a neighbour of `v` in `Z`, with all cells that contain them. The number of neighbours is bounded, so only a small share of vertices is
removed or loses a part of its link. On what is left the two ends of a street at a vertex go to the two ends of one loop, because the direction is constant along the street, and the two streets go to different loops. So the map is injective on the four vertical edge ends. The two vertical sides of a square have the same image, by the equations of
step 3 and because the parity corrects the exchange of names. So `X` almost carries `B` vertically, in the sense of `one-street-colouring-makes-tree-lattices-sofic`.

**Step 5: `Gamma` acts faithfully on `T_X`.** Let `L` be the subgroup of the elements that act trivially on `T_X`. It acts freely on the vertices of `T_A`, because `Gamma` acts freely on the vertices of `T_A x T_X`. So its image in `Aut(T_A)` is discrete, and `L` is isomorphic to it. Let `H` be the closure of the image of `Gamma` in `Aut(T_A)`. The
image of `L` is closed and normalized by the image of `Gamma`, hence by `H`.

*The local action.* The stabilizer in `Gamma` of the base vertex of `T_A` is generated by `x` and `y`. From the relators one reads what crossing a vertical edge does to the horizontal names: crossing `x` gives `a^-1 -> a -> b -> a^-1` and fixes `b^-1`; crossing `y` gives `a^-1 -> a -> b^-1 -> a^-1` and fixes `b`. These two 3-cycles generate the
alternating group on the four edge ends. It is 2-transitive, and the stabilizer of one point has order 3 and is transitive on the other three.

*`H` is transitive on paths without backtracking of every length.* `Gamma` is transitive on the vertices of `T_A`. Suppose that `n >= 1` is the smallest number such that the pointwise stabilizer `K` in `H` of some path `v_0,...,v_n` without backtracking is not transitive on the three continuations at `v_n`. There is such an `n >= 2` if `H` is not
transitive on longer paths, because of the local action. `K` acts on the continuations through a group of order 3, so it fixes all three. As `H` is transitive on paths of length `n`, this holds for every path of length `n`, also for the reversed one. So `K` fixes all continuations at both ends, then all continuations of these, and so on. Each vertex of
the tree is a neighbour of the end of a path of length `n` that is fixed by then, so `K` is trivial. But then `H` is discrete. This contradicts the irreducibility of `Gamma` (Janzen and Wise): for a cocompact lattice in a product of two trees, a discrete projection means that it is reducible (`caprace-tree-lattice-reducibility-and-rf`).

So `H` is transitive on the finite paths without backtracking of each length. As the stabilizer of a vertex in `H` is compact, it is transitive on the ends of `T_A`, and `H` is not compact. By items 1 and 3 of `burger-mozes-infinitely-transitive-tree-groups` its quasi-centre is trivial, and a discrete normal subgroup of `H` lies in the quasi-centre (item 2 there). So `L` is trivial.

**Item 1.** By step 4 and item 3 of `one-street-colouring-makes-tree-lattices-sofic`, with the two directions exchanged, there is a homomorphism from `Gamma` to a sofic group whose kernel acts trivially on `T_X`. By step 5 the kernel is trivial. So `Gamma` is sofic. QED

**Item 2.** Suppose that all rules hold at all points. Then nothing is removed in step 4, and `Z -> X` is a finite covering that carries `B` vertically without mistakes. In the proof of item 3 of `one-street-colouring-makes-tree-lattices-sofic` all vertices are right, and the complexes `P` are finite coverings of `X`. So each element of `Gamma` that acts
nontrivially on `T_X` acts nontrivially on the fibre of a finite covering of `X`. By step 5 this holds for all elements different from 1, so `Gamma` is residually finite. But it is not (Caprace, https://arxiv.org/abs/1709.05949v3, Section 4.6; Bondarenko and Kivva). QED
