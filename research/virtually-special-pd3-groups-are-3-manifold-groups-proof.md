---
rg: 2
id: virtually-special-pd3-groups-are-3-manifold-groups-proof
kind: route
title: The cutting tori are convex in the cube complex, hence so are the pieces between them, and Genevois's criterion makes the atoroidal pieces relatively hyperbolic
target: virtually-special-pd3-groups-are-3-manifold-groups
requires:
  - pd3-is-3-manifold-iff-pieces-relatively-hyperbolic
---

A subgroup of a group acting freely and cocompactly on a CAT(0) cube complex `X` is *convex cocompact* if it acts cocompactly on a nonempty convex
subcomplex of `X`.

## 1. Vertex groups are convex when edge groups are

**Lemma A (Fioravanti, arXiv:2603.11116, Proposition 4.1).** Let `G` act freely and cocompactly on a CAT(0) cube complex `X`, and cocompactly and without inversions on a tree `T`. If all edge
stabilizers are convex cocompact in `X`, then so are all vertex stabilizers.

*Proof.* Let `v` be a vertex of `T` and `K` its stabilizer. Choose a vertex `x_0` of `X`. As `G` acts freely and `T` is contractible, there is a `G`-equivariant continuous
map `f : X -> T` that sends vertices to vertices and `x_0` to `v`. Let `m_e` be the midpoint of an edge `e`. The sets `f^(-1)(m_e)` are closed and disjoint, they form a locally
finite family, and `G` permutes them. So `Stab(e)` acts cocompactly on `f^(-1)(m_e)`. By assumption `Stab(e)` acts cocompactly on a convex subcomplex. Iterated cubical
neighbourhoods of a convex subcomplex are convex (Haglund--Wise). So `Stab(e)` acts cocompactly on a convex subcomplex `Y_e` that contains
`f^(-1)(m_e)`. We choose `Y_(ge) = g Y_e`.

Let `D` be the closed star of `v` cut off at the midpoints of the edges at `v`, and `V` the set of vertices of `X` that `f` maps into `D`, that is, to `v`. It contains
`x_0`, and `K` has finitely many orbits on it. We claim that every vertex `z` of the convex hull of `V` lies in `V` or in some `Y_e` with `e` an edge at `v`. Suppose not. Then `f(z)` is not
`v`. Let `e` be the first edge on the path from `v` to `f(z)`. As `z` is not in `Y_e`, some hyperplane separates `z` from the convex subcomplex `Y_e`. Let `U` be the open
half-space that contains `z`. It is connected and does not meet `f^(-1)(m_e)`. So `f(U)` lies on the side of `m_e` that contains `f(z)`, and `U` contains no point of `V`. So the
hyperplane separates `z` from all of `V`, and `z` is not in the hull. This proves the claim.

`K` has finitely many orbits of edges at `v`, and `Stab(e)` is contained in `K` and acts cocompactly on `Y_e`. So `K` has finitely many orbits of vertices in the hull of `V`, and
this hull is a convex subcomplex on which `K` acts cocompactly. QED

## 2. Setting

Let `G_0` be a finite-index subgroup of `G` that is the fundamental group of a compact special cube complex and orientable. Finite covers of special complexes are special, so it
exists. It is enough to prove that `G_0` is the group of a closed aspherical 3-manifold (geometrization; J. A. Hillman, arXiv:1608.01407, Section 5). If `G_0` is virtually
`Z^3`, this is known (Thomas; Bowditch). Assume that it is not. Let `X` be the universal cover of the cube complex, and `T` the tree of the decomposition of `G_0` from
`pd3-is-3-manifold-iff-pieces-relatively-hyperbolic`. If there are no edges and `G_0` is atoroidal, it contains no `Z^2`. Then it is hyperbolic (A. Genevois, *Algebraic characterisations of
relatively hyperbolic special groups*, arXiv:1709.01258, Corollary 1.2), and the claim just named applies. If there are no edges and `G_0` is of Seifert
type, there is nothing to prove. So let there be edges.

*Edge groups are convex cocompact.* Let `P`, isomorphic to `Z^2`, be an edge group. Suppose that a finite-index subgroup of `P` lies in a virtually abelian subgroup of larger
rank. That subgroup contains `Z^3`, which has finite index in `G_0` by Strebel's theorem. This was excluded. So `P` is a highest abelian subgroup, and by the cubical flat
torus theorem (D. Wise and D. Woodhouse, arXiv:1510.00365, Theorem 3.6) it is convex cocompact.

Let `v` be a vertex of `T` whose group `K` is atoroidal and not of Seifert type, with boundary subgroups `Omega = {P_1, ..., P_n}`. By Lemma A, `K` acts freely and cocompactly on a
convex subcomplex `Z` of `X`. The quotient `Z/K` is a compact, locally convex subcomplex of the special complex `X/K`, so it is special.

## 3. Boundary subgroups are malnormal

**Lemma B.** Let `e` and `e'` be different edges at `v`. Then `Stab(e)` and `Stab(e')` intersect trivially.

*Proof.* Put `P = Stab(e)` and `P' = Stab(e')`, and let `z` be a nontrivial element of both. Both groups lie in the centralizer `C` of `z` in `G_0`. By Lemma 1 of
`pd3-is-3-manifold-iff-pieces-relatively-hyperbolic`, `P` and `P'` are not commensurable. Castel's Theorem 1 lists the possibilities for `C`; see also J. A. Hillman, *Poincare Duality in
Dimension 3* (2020), Theorem 10.11, for a proof that avoids a step of the original. If `z` is infinitely divisible, `C` has a subgroup
of index 2 that embeds in the rational numbers. If `C` is infinite cyclic, it does not contain `P` either. If `C` is `Z^2` or a Klein bottle group, `P` and `P'` are
commensurable. All this is impossible. So `C` is contained in the stabilizer of a vertex `s` of `T` of Seifert type, and `s` is not `v`. Let `e_1` be the first edge on the path from
`v` to `s`. Both `P` and `P'` fix `v` and `s`, so they are contained in `Stab(e_1)`, with finite index because all three are `Z^2`. By Lemma 1, `e = e_1 = e'`. QED

The lemma is also contained in Scott--Swarup, *Canonical decompositions for Poincare duality pairs*, arXiv:math/0703890, Proposition 5.3.

## 4. The atoroidal pieces are relatively hyperbolic

Genevois, Theorem 1.3: the fundamental group `K` of a compact special cube complex is hyperbolic relative to a finite collection `Omega` of subgroups if
the subgroups are convex cocompact, the collection is malnormal, and every abelian subgroup of `K` that is not virtually cyclic is conjugate into one of them.
- *Convex cocompact.* `K` has infinite index in `G_0`, so it has cohomological dimension at most 2 and contains no `Z^3`. So `P_i` is highest in `K`, and
  Theorem 3.6 of Wise and Woodhouse applies to the action of `K` on `Z`.
- *Malnormal.* This is Lemma B, because the edges at `v` correspond to the cosets of the `P_i` in `K`.
- *Abelian subgroups.* Abelian subgroups of `K` are finitely generated, because `K` acts properly and cocompactly on a CAT(0) space. So one that is not
  cyclic is `Z^2`, and it is conjugate into some `P_i` because `K` is atoroidal.

So `K` is hyperbolic relative to `Omega`. This holds for every atoroidal vertex group that is not of Seifert type. By
`pd3-is-3-manifold-iff-pieces-relatively-hyperbolic`, `G_0` is the group of a closed aspherical 3-manifold. QED

**Remark (without the results of 2026).** In the claim used at the end, Cannon's conjecture enters for a hyperbolic `G_0` and for the pieces `K`. All of them act freely and
cocompactly on CAT(0) cube complexes. So the first can be replaced by the theorem of Markovic and Haissinsky (with
geometrization, as it gives a finite-index subgroup), and the second by Corollary 6.2 of Groves and Manning.
