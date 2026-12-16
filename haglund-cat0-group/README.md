# A CAT(0) group that is not virtually the group of a nonpositively curved simple complex of finite groups

**In short.** This package answers only the last sentence of Haglund's Problem 20, for complexes of
*finite* groups with *complete* developments. The printed question names neither condition; that the
local groups are finite is our reading. If infinite local groups are allowed, the question has a trivial
answer; without completeness it has one if nonpositive curvature is only asked near each point. The
step from "nonpositively curved" to the property used in the Lean statement is quoted, not proved. No
earlier answer was found in print, but the answer follows from a theorem of Raghunathan of 1984, and
also from one of Bridson of 1998, by an easy splitting argument (see "An answer was close at hand since
1984"). AI agents, directed by Sauers, found the argument and wrote the Lean proof and this text. No
human expert has reviewed this work.

A complex of groups is a way to describe a group that acts on a polyhedral complex: it records the
quotient, the stabilizers of the cells, the inclusions between them, and certain *twisting elements*
that measure how far the inclusions are from being compatible. It is *simple* if all twisting elements
are trivial. Frédéric Haglund asked, in a list of problems printed in 2008, whether every CAT(0) group
is, up to finite index, the fundamental group of a simple complex of groups that is nonpositively
curved. The answer is no, for complexes of finite groups with complete developments. This package gives
an explicit group and proves the Lean statement completely: it has no hypothesis taken from the
literature.

## What this builds on

Works marked with ° were not opened for this package; they are cited from the works named here or from
general knowledge. The others were read, by AI agents, in the parts that are used.

**The question and its notions**

* The question is Frédéric Haglund's. It was printed in 2008 by Benson Farb, Chris Hruska and Anne Thomas
  (full reference below).
* Complexes of groups are due to S. Gersten and J. Stallings (*Non-positively curved triangles of
  groups*°, in: Group Theory from a Geometrical Viewpoint, 1991) and to A. Haefliger (*Complexes of groups
  and orbihedra*°, in the same book). That a nonpositively curved complex of groups is developable is a
  theorem of Stallings and Haefliger. Complexes of groups, "simple" and "nonpositively curved" are defined
  in section 2.3 of the problem list, which only sketches the fundamental group. For the fundamental group,
  small categories without loops, CAT(0) spaces and proper actions the source is M. R. Bridson and
  A. Haefliger, *Metric Spaces of Non-Positive Curvature*°, Springer 1999. These definitions, and the numbers
  from that book in our files, were written from memory. The numbers were then compared with open papers
  that quote the book, not with the book.
* CAT(0) spaces were named by M. Gromov (*Hyperbolic groups*°, 1987), after É. Cartan, A. D. Alexandrov
  and V. A. Toponogov.

**The steps of the proof**

* *The group.* Without the central subgroup of order 5 it is exactly the first example, `G_P` on page 2, of
  Ian Leary and Ashot Minasyan, *Commensurating HNN extensions: nonpositive curvature and biautomaticity*,
  Geometry & Topology 25 (2021), 1819-1860, [arXiv:1907.03515](https://arxiv.org/abs/1907.03515). They
  proved that it is a CAT(0) group, by the action on the product of a tree and the plane that is used here,
  and decided which groups of this kind are residually finite, after S. Andreadakis, E. Raptis and
  D. Varsos (1986)°. HNN extensions are due to G. Higman, B. H. Neumann and H. Neumann, *Embedding theorems
  for groups*°, J. London Math. Soc. 24 (1949), 247-254, with the lemma of J. L. Britton, *The word
  problem*°, Ann. of Math. 77 (1963), 16-32. Both are in Mathlib, by C. Hughes.
* *A central element in every subgroup of finite index.* The first finite central extensions of this kind
  are due to P. Deligne, *Extensions centrales non résiduellement finies de groupes arithmétiques*°, C. R.
  Acad. Sci. Paris 287 (1978), 203-208. M. S. Raghunathan proved it for the cocompact lattices described
  below, in 1984. M. V. Nori, and independently F. Catanese and J. Kollár, used his theorem for fundamental
  groups of projective varieties, as D. Toledo reports (*Projective varieties with non-residually finite
  fundamental group*, Publ. Math. IHES 77 (1993), 103-119). Our proof, by repeated conjugation with the
  stable letter, is similar to the known argument for groups of G. Baumslag and D. Solitar, *Some
  two-generator one-relator non-Hopfian groups*°, Bull. Amer. Math. Soc. 68 (1962), 199-201.
* *Finite local groups that no finite covering removes.* D. T. Wise found the first compact examples
  (thesis, 1996°; *Complete square complexes*, Comment. Math. Helv. 82 (2007), Example 9.7). M. R. Bridson
  has another one (*Controlled embeddings into groups that have no non-trivial finite quotients*, Geometry
  & Topology Monographs 1 (1998), [arXiv:math/9810188](https://arxiv.org/abs/math/9810188), 3.7), and
  S. Hughes has CAT(0)
  lattices in products of trees that are not virtually torsion-free
  ([arXiv:2105.02847](https://arxiv.org/abs/2105.02847)°).
* *The tree.* Groups that act on trees: J.-P. Serre, *Arbres, amalgames, SL₂*°, Astérisque 46 (1977),
  written with H. Bass. Lengths that define a tree: R. C. Lyndon, *Length functions in groups*°, Math.
  Scand. 12 (1963), and I. M. Chiswell, *Abstract length functions in groups*°, Math. Proc. Cambridge
  Philos. Soc. 80 (1976). The four-point condition is known from P. Buneman, *A note on the metric
  properties of trees*°, J. Combin. Theory Ser. B 17 (1974). Our tree of functions is similar to the hulls
  of J. R. Isbell (1964)° and A. W. M. Dress (1984)°.
* *Fixed points.* An isometry of finite order of a complete CAT(0) space has a fixed point: É. Cartan°, and
  F. Bruhat and J. Tits, *Groupes réductifs sur un corps local I*°, Publ. Math. IHES 41 (1972). The problem
  list quotes the theorem in section 2.2. The inequality by which we check CAT(0) is the theorem of
  M. Stewart (1746) with "at most" in the place of "equal"; for midpoints it is the inequality of Bruhat
  and Tits.
* *Simple complexes split.* This is close to folklore. We know no source for exactly this statement.
* *The first proof* of the answer in this project used the simple groups of M. Burger and S. Mozes,
  *Lattices in product of trees*°, Publ. Math. IHES 92 (2000), 151-194. The proof here does not.
* *Lean 4 and Mathlib*, with the work of all their contributors.

We claim no approval by anybody cited here.

## The question

Benson Farb, Chris Hruska and Anne Thomas, *Problems on automorphism groups of nonpositively curved
polyhedral complexes and their lattices*, arXiv:0803.2484v2 (2008), Problem 20 (Haglund), page 24:

> Find a nonpositively curved complex of groups G(Y) which is not finitely covered by a simple
> complex of groups. Do this in the negatively curved setting as well. Is there a CAT(0) group Γ
> which is not virtually the fundamental group of *any* (nonpositively curved) simple complex of
> groups?

**Year: 2008.** The problem is in version 2 of the list, of 18 June 2008, and not in version 1, of 17 March
2008. We found no older source, and we do not know whether Haglund asked it elsewhere before. The list was
also printed in *Geometry, Rigidity, and Group Actions*, University of Chicago Press 2011, 515-560; we did
not open the book.

**Only the last sentence is answered here.** The first sentence is not part of the Lean proof. It
follows from an older example of Bridson (arXiv:math/9810188, 3.7) by a short argument of ours. Bridson
himself says only (page 13) that such a complex is not finitely covered by one with trivial local
groups; the paper does not mention simple complexes with nontrivial local groups. In his example one point has
the local group `ℤ/2`, all other local groups are trivial, and every finite covering has such a point.
Its link in the development is one circle. If all twisting elements were trivial, this link would
consist of two circles. The second sentence, on the negatively curved setting, is not treated.

**Search for earlier answers.** No earlier answer to the last sentence was found. AI agents searched
the web several times up to 16 December 2026, and the arXiv and Zenodo records of 2026 in the DataCite
register; most hits were judged by title or excerpt. On that day an AI agent searched the text of 13
papers that cite the list, 7 of them among the 12 that zbMATH data show, for Problem 20 and found nothing;
five of the 12 were not opened.

## The statement

[`HaglundCat0Group/Challenge.lean`](HaglundCat0Group/Challenge.lean) states the result using only
Mathlib and the definitions in that file. In words: there is a group `Γ` that acts properly and
cocompactly by isometries on a nonempty CAT(0) space, such that for every subgroup `H` of finite
index, every small category without loops `Y`, every complex of groups `G(Y)` and every object `σ₀`:
if `G(Y)` is simple, all its local groups are finite and it has a CAT(0) development, then `H` is not
isomorphic to `π₁(G(Y), σ₀)`.

Differences from the printed question:

* **Nonpositive curvature** is replaced by `HasCAT0Development`: the fundamental group acts by
  isometries on a complete CAT(0) space such that the stabilizer of each point lies in a conjugate of
  a local group. A nonpositively curved complex of groups has this property, by theorems of Stallings,
  Haefliger, Cartan and Hadamard, if its development is a complete geodesic space, in particular if `Y`
  has finitely many isometry types of cells. This step is quoted and not proved in Lean. Among the
  complexes with complete developments the theorem excludes at least all that the question asks for.
* **Complete developments.** The theorem says nothing about nonpositively curved complexes whose
  development is not complete. This makes it weaker than a literal "yes". But if nonpositive curvature
  is only asked near each point, then without completeness the question has a trivial answer: every
  finitely presented group is the fundamental group of an open subset of five-dimensional Euclidean
  space, which is flat and can be triangulated by infinitely many straight simplices. The problem list
  asks that whole stars are CAT(0). We do not know whether these subsets have triangulations of that
  kind.
* **The local groups are finite: this is our reading.** They are finite for proper actions, but the
  printed question does not say it, so this too makes the theorem weaker than a literal "yes". Without
  it the question has a
  trivial answer: every CAT(0) group is the local group of a complex of groups over one point.
* `Y` is any small category without loops, as in Bridson and Haefliger, not only the category of cells
  of a polyhedral complex. It need not be finite or connected.

## The proof

**The group.** Let `P` be the set `ℤ[i] × ℤ/5` with the product
`(v, c)(w, d) = (v + w, c + d + ω(v, w))`, where `ω(v, w)` is the determinant of `v` and `w` modulo 5.
This is a central extension of `ℤ[i]` by `ℤ/5`. Since `2 - i` and `2 + i` have norm 5, the
elements `((2 - i) w, c)` form a subgroup `A`, the elements `((2 + i) w, c)` a subgroup `B`, and
`((2 - i) w, c) ↦ ((2 + i) w, c)` is an isomorphism `φ : A → B`. The group `Γ` is the HNN extension of
`P` with stable letter `t` and `t a t⁻¹ = φ(a)`. The element `z = (0, 1)` is central and has order 5.
Modulo `z` this is one of the groups of Leary and Minasyan.

1. **`z` lies in every subgroup of finite index.** A subgroup of finite index without `z` contains a
   normal one of finite index without `z`. So let `N` be normal of finite index with `z ∉ N`. If
   `(v, c) ∈ N`, then all commutators of `(v, c)` with elements of `P` are powers of `z` in `N`, so
   `ω(v, w) = 0` for all `w`, and 5 divides `v`. Conjugation by `t` replaces `v` by
   `v (2 + i)/(2 - i)`. By induction all powers of `2 - i` divide `v`, so `v = 0`. This is impossible,
   since `N` contains a power of `(1, 0)` (`Group.lean`).
2. **`Γ` is a CAT(0) group.** It acts on its Bass-Serre tree, and on the plane `ℂ`: `(v, c)` by the
   translation by `v`, and `t` by the rotation `x ↦ x (2 + i)/(2 - i)`. On the product of the tree and
   the plane the action is proper and cocompact (`Action.lean`). The tree is built from the lengths of
   normal forms, through the four-point condition (`Length.lean`, `Hull.lean`). CAT(0) is checked by
   the inequality of Stewart (`Comparison.lean`).
3. **All elements of finite order of `Γ` are powers of `z`.** Such an element has a fixed point
   (`FixedPoint.lean`), so it is conjugate into `P`, where only the powers of `z` have finite order
   (`Action.lean`).
4. **Simple complexes split.** If all twisting elements are trivial, then killing the local groups
   defines an endomorphism `r` of the fundamental group with `r ∘ r = r`. If the local groups are finite
   and there is a CAT(0) development, then `r` kills every element of finite order, because such an
   element has a fixed point, and each `g r(g)⁻¹` is a product of elements of finite order
   (`Simple.lean`).
5. **The end.** Suppose that `H` has finite index in `Γ` and is the fundamental group of such a
   complex. By 3 and 4, the elements of `H` fixed by `r` form a subgroup `S`, and `g r(g)⁻¹` is a power
   of `z` for all `g` in `H`. So `S` has finite index in `Γ`, and by 1 it contains `z`. But `r(z) = 1`,
   so `z = r(z) = 1`, a contradiction.

## An answer was close at hand since 1984

**From lattices.** M. S. Raghunathan (*Torsion in cocompact lattices in coverings of Spin(2,n)*, Math.
Ann. 266 (1984), 403-419) proved for odd `n ≥ 3`: every lattice in the universal covering of `Spin(2,n)`
contains `8 π₁`, where `π₁ ≅ ℤ` is the kernel of the covering map. The corrigendum (Math. Ann. 303
(1995), 575-578) repairs one step of the proof and confirms the result. Take a cocompact lattice there
whose image in the adjoint group is torsion-free, and divide it by `8m π₁` with `m ≥ 2`. The quotient
acts properly and cocompactly on the symmetric space, so it is a CAT(0) group. All its elements of
finite order lie in a finite central subgroup, and `8 π₁ / 8m π₁`, of order `m`, lies in every subgroup
of finite index. By the argument of steps 4 and 5 this group answers the question too. The agents of
this project read the statement of the theorem, the introduction of the paper and the corrigendum, not
the proof.

**From complexes without finite coverings.** A second way is more elementary, and what it needs was in
print ten years before the list. By Theorem C of M. R. Bridson (arXiv:math/9810188, 1998, page 2) a flat
torus embeds isometrically in a compact connected nonpositively curved complex `K` of dimension 2 without
nontrivial finite-sheeted coverings. Let `p` be a prime.

* `K` has no cells of dimension 3, so `H₂` of the torus injects into `H₂(K)`, and `H₂(K)` is not 0. The
  group `π₁(K)` has no finite quotients, so `H₁(K) = 0`. Hence `H²(K; ℤ/p) = Hom(H₂(K), ℤ/p)` is not 0.
  Since `K` is aspherical, `π₁(K)` has a central extension `E` by `F = ℤ/p` that does not split.
* `E` acts properly and cocompactly on the universal covering of `K`, where `F` acts trivially. So `E` is a
  CAT(0) group.
* `E` has no proper subgroup of finite index. Such a subgroup would map onto `π₁(K)` and not contain `F`, so
  it would split the extension.
* `π₁(K)` is torsion-free, so all elements of finite order of `E` lie in `F`. If `E` were the group of a
  simple complex as in step 4, the kernel of `r` would be `F`, and `r` would split the extension.

Both arguments from these theorems to the question are ours, and they are not part of the Lean proof. What
was not found in print is a link between such groups and Haglund's question, and the example used here.

An earlier proof of the same answer, in the notes of this project, uses the simple groups of Burger
and Mozes. The proof here needs neither them nor any other deep theorem.

## Checking it

`comparator-haglund-cat0-group.json` names the compared theorem. The workflow `Palomar package` builds
the package, prints the axioms of the compared theorem (only `propext`, `Classical.choice` and
`Quot.sound` are allowed) and, when the commit message asks for it, runs the complete Palomar preflight.
`HaglundCat0Group/ModelTests.lean` tries every definition on known examples and is not part of the
statement. When this text was written, the proof had been compiled with Lean and Mathlib v4.32.0 on
another branch of this repository, and not yet with v4.37.0. Among the tests: an uncountable group is
not a CAT(0) group, and the projective plane with trivial local groups has no CAT(0) development.

## How it was made

AI agents, directed by Sauers, found the argument and the group and wrote the Lean proof and all text. The
AI systems used are not named here. Two separate AI agents that had no part in the
proof compared the statement with the printed question and found no wrong definition; both found that
the remarks had claimed too much for developments that are not complete, and this was corrected. No
human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
