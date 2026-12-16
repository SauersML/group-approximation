# A CAT(0) group that is not virtually the group of a nonpositively curved simple complex of finite groups

**In short.** This package answers only the last sentence of Haglund's Problem 20, for complexes of
*finite* groups with *complete* developments. The printed question names neither condition; without
either one it has a trivial answer. The step from "nonpositively curved" to the property used in the
Lean statement is quoted, not proved. No earlier answer was found in print, but the answer follows
from a theorem of Raghunathan of 1984 by an easy splitting argument (see "What is not new"). No human
expert has reviewed this work.

A complex of groups is a way to describe a group that acts on a polyhedral complex: it records the
quotient, the stabilizers of the cells, the inclusions between them, and certain *twisting elements*
that measure how far the inclusions are from being compatible. It is *simple* if all twisting
elements are trivial. Frédéric Haglund asked whether every CAT(0) group is, up to finite index, the
fundamental group of a simple complex of groups that is nonpositively curved. The answer is no, for
complexes of finite groups with complete developments; without these two conditions the question has a
trivial answer. This package gives an explicit group and proves the Lean statement completely: it has
no hypothesis taken from the literature.

## The question

Benson Farb, Chris Hruska and Anne Thomas, *Problems on automorphism groups of nonpositively curved
polyhedral complexes and their lattices*, arXiv:0803.2484v2 (2008), Problem 20 (Haglund), page 24:

> Find a nonpositively curved complex of groups G(Y) which is not finitely covered by a simple
> complex of groups. Do this in the negatively curved setting as well. Is there a CAT(0) group Γ
> which is not virtually the fundamental group of *any* (nonpositively curved) simple complex of
> groups?

**Only the last sentence is answered here.** The first sentence follows from examples of Wise (thesis,
1996; *Complete square complexes*) and of Bridson (arXiv:math/9810188) that are older than the list.
The negatively curved part is not treated.

**Search for earlier answers.** No earlier answer to the last sentence was found. AI agents searched
the web several times up to 16 December 2026; on that day one of them also looked at the three papers
that cite the list in Semantic Scholar (by title) and at the arXiv and Zenodo records of 2026 in the
DataCite register. Most hits were judged by title or excerpt. There was no systematic search through
all papers that cite the list.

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
  development is not complete. This makes it weaker than a literal "yes". Without completeness the
  question has a trivial answer: every finitely presented group is the fundamental group of an open
  subset of five-dimensional Euclidean space, which can be triangulated by infinitely many straight
  simplices.
* **The local groups are finite**, as they are for proper actions. The printed question does not say
  this, so this too makes the theorem weaker than a literal "yes". Without it the question has a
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

**What is not new.** The groups without the centre are due to Ian Leary and Ashot Minasyan
(*Commensurating HNN extensions: nonpositive curvature and biautomaticity*, Geometry & Topology 25
(2021), arXiv:1907.03515), who proved that they are CAT(0) and decided which are residually finite.
Finite central extensions in which a central element lies in every subgroup of finite index go back
to Deligne (1978). CAT(0) groups in which every subgroup of finite index has torsion were known
before, among others from Wise and from Sam Hughes (arXiv:2105.02847). The splitting in step 4 is
close to folklore.

**An answer was close at hand since 1984.** M. S. Raghunathan (*Torsion in cocompact lattices in
coverings of Spin(2,n)*, Math. Ann. 266 (1984), 403-419) proved for odd `n ≥ 3`: every lattice in the
universal covering of `Spin(2,n)` contains `8 π₁`, where `π₁ ≅ ℤ` is the kernel of the covering map. The
corrigendum (Math. Ann. 303 (1995), 575-578) repairs one step of the proof and confirms the result. Take
a cocompact lattice there whose image in the adjoint group is torsion-free, and divide it by `8m π₁` with
`m ≥ 2`. The quotient acts properly and cocompactly on the symmetric space, so it is a CAT(0) group. All
its elements of finite order lie in a finite central subgroup, and `8 π₁ / 8m π₁`, of order `m`, lies in
every subgroup of finite index. By the argument of steps 4 and 5 this group answers the question too. The
agents of this project read the statement of the theorem, the introduction of the paper and the
corrigendum, not the proof. What was not found in print is the link to Haglund's question and the example
used here.

An earlier proof of the same answer, in the notes of this project, uses the simple groups of Burger
and Mozes. The proof here needs neither them nor any other deep theorem.

## Checking it

`comparator-haglund-cat0-group.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit message asks for it, runs the
complete Palomar preflight. `HaglundCat0Group/ModelTests.lean` tries every definition on
known examples and is not part of the statement. Among them: an uncountable group is not a CAT(0)
group, and the projective plane with trivial local groups has no CAT(0) development.

## How it was made

The project is directed by Sauers. The mathematics, the Lean files and this text were written by AI
agents (Claude, by Anthropic), running in Claude Code. Two separate AI agents that had no part in the
proof compared the statement with the printed question and found no wrong definition; both found that
the remarks had claimed too much for developments that are not complete, and this was corrected. No
human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
