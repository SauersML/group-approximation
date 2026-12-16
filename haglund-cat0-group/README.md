# A CAT(0) group that is not virtually the group of a nonpositively curved simple complex of finite groups

**The question.** Frédéric Haglund asked it in the problem list of Benson Farb, Chris Hruska and Anne Thomas, *Problems on
automorphism groups of nonpositively curved polyhedral complexes and their lattices*
([arXiv:0803.2484v2](https://arxiv.org/abs/0803.2484v2), June 2008), as the last sentence of Problem 20:

> "Is there a CAT(0) group Γ which is not virtually the fundamental group of *any* (nonpositively curved) simple complex of groups?"

**The answer.** Yes, for complexes of finite groups with complete developments: an explicit group, built from the Gaussian integers
and one element of order 5, is an example.

**Why it is interesting.** A group that acts on a polyhedral complex can be rebuilt from the quotient, the stabilizers of the cells,
the inclusions between them, and *twisting elements* that measure how far these inclusions are from fitting together. This is a
complex of groups. It is *simple* if there is no twisting. The question asks whether one can always avoid twisting by passing to a
subgroup of finite index. One cannot: twisting can hide in a finite central subgroup that no subgroup of finite index avoids.

## What is proved

**`main_result`.** There is a group `Γ` that acts properly and cocompactly by isometries on a nonempty CAT(0) space, such that no
subgroup of finite index in `Γ` is isomorphic to the fundamental group of a simple complex of finite groups with a CAT(0)
development.

A *CAT(0) development* is an action of the fundamental group by isometries on a nonempty complete CAT(0) space in which the
stabilizer of every point lies in a conjugate of a local group. The complex of groups may live over any small category without
loops, finite or not. No published theorem stands as a hypothesis.

## The idea

In the fundamental group of a simple complex the elements of finite order split off. In `Γ` they form a central subgroup of order 5
that lies in every subgroup of finite index, so there they never split off.

**The group.** Let `P` be the set `ℤ[i] × ℤ/5` with `(v, c)(w, d) = (v + w, c + d + ω(v, w))`, where `ω(v, w)` is the determinant of
`v` and `w` modulo 5. Add a letter `t` with `t ((2 - i)w, c) t⁻¹ = ((2 + i)w, c)` for all `w` and `c`. This HNN extension is `Γ`, and
`z = (0, 1)` is central of order 5.

1. **`z` lies in every subgroup of finite index.** Otherwise there is a normal subgroup `N` of finite index without `z`. Let `(v, c)`
   be in `N`. Its commutators with `P` are powers of `z` in `N`, hence trivial, so 5 divides `v`. Conjugation by `t` replaces `v` by
   `v(2 + i)/(2 - i)`, and the same holds again. So every power of `2 - i` divides `v`, and `v = 0`. But `N` contains a power of
   `(1, 0)`.
2. **`Γ` is a CAT(0) group.** It acts on its Bass-Serre tree and on the plane, `(v, c)` by the translation by `v` and `t` by the
   rotation `x ↦ x(2 + i)/(2 - i)`. On the product of tree and plane the action is proper and cocompact.
3. **The elements of finite order of `Γ` are the powers of `z`.** Such an element has a fixed point, so it is conjugate into `P`.
4. **Simple complexes split.** Without twisting one may kill all local groups. This gives an endomorphism `r` of the fundamental
   group with `r ∘ r = r`. It kills every element of finite order, because such an element has a fixed point, and each `g r(g)⁻¹` is a
   product of elements of finite order.
5. **The end.** Let `H` have finite index in `Γ` and be the group of such a complex. By 3 and 4 every `g r(g)⁻¹` is a power of `z`, so
   the elements fixed by `r` form a subgroup of finite index. By 1 it contains `z`. Hence `z = r(z) = 1`, a contradiction.

## What others can use

- **`ComplexOfGroups.exists_retraction`.** Let `G(Y)` be a simple complex of finite groups with a CAT(0) development. Its fundamental
  group has an endomorphism `r` with `r ∘ r = r` that kills all elements of finite order, and `g r(g)⁻¹` lies in every subgroup that
  contains all elements of finite order.
- **`no_simple_subgroup`.** Let all elements of finite order of a group `Γ` lie in one finite subgroup, and let some `z ≠ 1` of finite
  order lie in every subgroup of finite index. Then no subgroup of finite index is the group of a complex as above.
- **`Hull`.** Every nonempty space `V` with the four-point condition of trees spans a geodesic space `Hull V` with the same condition,
  on which the isometries of `V` act (`Hull.isGeodesic`, `Hull.fourPoint`, `Hull.mapHom`). It is CAT(0), by `stewart_of_fourPoint` and
  `isCAT0_of_stewart`. For the cosets of the base group in any HNN extension (`fourPoint_vertex`) it is the Bass-Serre tree.
- **`IsCAT0.exists_fixed`.** An isometry of finite order of a nonempty complete CAT(0) space has a fixed point.

## What this builds on, and what is added

We did not open the works marked °.

**An answer was close at hand.** It follows in a few lines from a theorem of M. R. Bridson of
[1998](https://arxiv.org/abs/math/9810188) (Theorem C): there is a compact nonpositively curved complex `K` of dimension 2 that
contains a flat torus and has no nontrivial finite covering. So `H₁(K) = 0` and `H₂(K) ≠ 0`, and `π₁(K)` has a central extension
`E` by `ℤ/p` that does not split. `E` is a CAT(0) group without proper subgroups of finite index, and its elements of finite order
are those of `ℤ/p`. By step 4 it is not the group of a complex as above. In the same way an answer follows from a theorem of M. S.
Raghunathan on cocompact lattices in the universal covering of `Spin(2, n)`, `n ≥ 3` odd ([1984](https://eudml.org/doc/163865),
corrigendum 1995). We know no text that connects either theorem with Haglund's question. Added here are this connection, the group
`Γ`, and the Lean proof.

**The group.** `Γ/⟨z⟩` is the first example of I. J. Leary and A. Minasyan ([2021](https://arxiv.org/abs/1907.03515)), who proved
that it is a CAT(0) group by the action used here. Finite central subgroups inside every subgroup of finite index go back to P.
Deligne (1978)°; D. Toledo (1993) reports how M. V. Nori, F. Catanese and J. Kollár used them. Step 1 is similar to an argument
for groups of G. Baumslag and D. Solitar (1962)°. D. T. Wise (1996°, 2007), Bridson (1998) and S. Hughes (2022)° have CAT(0)
groups with torsion in every subgroup of finite index.

**The notions and tools.** Complexes of groups are due to S. Gersten and J. Stallings (1991)° and A. Haefliger (1991)°, CAT(0)
spaces to M. Gromov (1987)° after É. Cartan, A. D. Alexandrov and V. A. Toponogov. The standard source is the book of Bridson and
Haefliger, *Metric Spaces of Non-Positive Curvature* (1999)°. We did not have it: the definitions were written from memory, and
those of complexes of groups were compared with the problem list. HNN extensions are due to G. Higman, B. H. Neumann and H.
Neumann (1949)°, their normal form to J. L. Britton (1963)°; both are in Mathlib, by C. Hughes. Groups that act on trees are the
subject of J.-P. Serre and H. Bass (1977)°; trees as metric spaces go back to R. C. Lyndon (1963)°, I. M. Chiswell (1976)°, P.
Buneman (1974)°, J. R. Isbell (1964)° and A. W. M. Dress (1984)°. The fixed point theorem is by Cartan°, F. Bruhat and J. Tits
(1972)°, and the inequality for CAT(0) comes from M. Stewart's theorem (1746). Everything rests on Lean and Mathlib.

## Scope

By theorems of Stallings, Haefliger, Cartan and Hadamard every nonpositively curved complex of groups with a complete development
has a CAT(0) development as defined above, for example if it has finitely many isometry types of cells. This step is quoted, not
proved in Lean. The theorem says nothing about complexes whose development is not complete, or about infinite local groups. The
printed question names neither condition; finite local groups are our reading, since otherwise every group is the group of a
simple complex over one point. The other sentences of Problem 20 are not treated.

## How it was made

AI agents, directed by Sauers, found the argument, formalized it and wrote all texts. The AI systems used are not named here. No
human expert has reviewed this work. We claim no approval by anybody cited here. Licence: Apache 2.0.
