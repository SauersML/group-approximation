# A group in the class of Monod and Shalom that is not acylindrically hyperbolic

N. Monod and Y. Shalom introduced a class of countable groups, `C_reg`, as a cohomological form of
negative curvature: `G` is in `C_reg` if its second bounded cohomology with coefficients in the regular
representation, `H²_b(G; ℓ²(G))`, is not zero. Every countable acylindrically hyperbolic group is in
`C_reg`. I. Belegradek asked whether the converse holds. This package proves in Lean that it does not:
there is a countable group in `C_reg` that is not acylindrically hyperbolic. The group is not finitely
generated.

The Lean files are those of commit `5ee5581fc0cc7e4905ff52c8522fb161bdd63e51`. GitHub Actions run
49870199598 built them on 16 December 2026 without errors, and Lean's kernel accepted all proofs a second
time. Later commits change only this file and `formalization.yaml`.
The build was made when the package had a branch of its own. It has been moved into this folder since, and no Lean file was
changed.

## The question

I. Belegradek, *Topology of open nonpositively curved manifolds*,
[arXiv:1306.1256v3](https://arxiv.org/abs/1306.1256v3), section "Monod-Shalom's class and rank one
elements", Question 8.2, page 16:

> Is every group in `C_reg` acylindrically hyperbolic?

The class is defined there for countable groups. The question has the same words in versions 1 and 2
(page 15) and in version 3 (page 16). Version 1 is of 5 June 2013, so the question is from 2013.

**What was known.**

- E. Breuillard, M. Kalantar, M. Kennedy and N. Ozawa, *C\*-simplicity and the unique trace property for
  discrete groups*, [arXiv:1410.2518](https://arxiv.org/abs/1410.2518), page 22, write: "The classes
  `C_reg` and `D_reg` both properly contain the class of acylindrically hyperbolic groups". They give no
  example and no reference for the word "properly". For `C_reg` we found no source. So the answer may have
  been known to experts; what is offered here is an example with a proof. The sentence is already in the first
  version, of 9 October 2014, on page 7.
- Torsion groups of Osin (2009) and Lück-Osin (2011) are not acylindrically hyperbolic and lie in `D_reg`;
  whether they lie in `C_reg` was not known (Thom 2009, Osin 2015). Here `D_reg` is Thom's class of the
  non-amenable groups `G` that have an unbounded quasi-cocycle into `ℓ²(G)`. The sources: D. Osin,
  *L²-Betti numbers and non-unitarizable groups without free subgroups*, Int. Math. Res. Not. 2009,
  [arXiv:0812.2093](https://arxiv.org/abs/0812.2093), Theorem 2.3; W. Lück and D. Osin, *Approximating the
  first L²-Betti number of residually finite groups*, J. Topol. Anal. 3 (2011); A. Thom, *Low degree bounded
  cohomology and L²-invariants for negatively curved groups*, Groups Geom. Dyn. 3 (2009),
  [arXiv:0710.4207](https://arxiv.org/abs/0710.4207), Remark 2.7; D. Osin, *On acylindrical hyperbolicity of
  groups with positive first ℓ²-Betti number*, [arXiv:1501.03066](https://arxiv.org/abs/1501.03066).
- A. Minasyan and D. Osin, *Acylindrical hyperbolicity of groups acting on trees*,
  [arXiv:1310.6289](https://arxiv.org/abs/1310.6289), ask a related question for finitely presented
  groups, and write that they do not really believe in a positive answer in full generality. This package
  says nothing about finitely presented or finitely generated groups. On paper only, a stronger statement is
  proved ([page](https://github.com/SauersML/group-approximation/blob/main/research/finitely-generated-torsion-group-in-monod-shalom-class.md), Theorem 2): every
  non-elementary hyperbolic group has an infinite torsion quotient in `C_reg`. So there are finitely generated
  examples too. AI agents found and wrote that proof. It is not part of this Lean package, and no human expert
  has checked it.

We found no earlier answer with a proof in two searches on 16 December 2026, both made by AI agents. The
first was a web search, together with the titles of the papers that cite Belegradek, Minasyan and Osin, and
Bucher et al. The second covered the papers that cite 13 sources on these classes,
zbMATH and MathOverflow. The full text of 416 citing papers on arXiv was searched; three more on arXiv were
not. Also not covered: MathSciNet, Google Scholar, and the printed book chapter of Belegradek's survey.

## What this builds on

**The question and its notions.**

- The question is Belegradek's. The survey also gives the definitions in the form used here.
- The class `C_reg` is due to N. Monod and Y. Shalom, *Orbit equivalence rigidity and bounded
  cohomology*, Ann. of Math. 164 (2006), and *Cocycle superrigidity and bounded cohomology for negatively
  curved spaces*, J. Differential Geom. 67 (2004). According to Minasyan and Osin, Monod had asked before
  whether the class has a geometric characterization (*An invitation to bounded cohomology*, ICM 2006,
  Problem J).
- Acylindrically hyperbolic groups are due to D. Osin, *Acylindrically hyperbolic groups*,
  [arXiv:1304.1246](https://arxiv.org/abs/1304.1246). Osin credits acylindricity to Z. Sela for trees and
  to B. Bowditch for metric spaces. Hyperbolic spaces, their boundary and limit sets are M. Gromov's.
- That acylindrically hyperbolic groups are in `C_reg`, which makes the question natural, is due to
  U. Hamenstädt, *Bounded cohomology and isometry groups of hyperbolic spaces*, J. Eur. Math. Soc. 10
  (2008). It also follows from M. Hull and D. Osin, *Induced quasicocycles on groups with hyperbolically
  embedded subgroups*, Algebr. Geom. Topol. 13 (2013), and from M. Bestvina, K. Bromberg and K. Fujiwara,
  *Bounded cohomology with coefficients in uniformly convex Banach spaces*, Comment. Math. Helv. 91
  (2016). It is not used in the proof.

**The proof.**

- *Cocycles extend over trees* is an idea of M. Bucher, M. Burger, R. Frigerio, A. Iozzi, C. Pagliantini and
  M. B. Pozzetti, *Isometric embeddings in bounded cohomology*,
  [arXiv:1305.2612](https://arxiv.org/abs/1305.2612), Theorem 1 and its proof in Section 4: project a tuple
  to the star of each vertex of the tree, evaluate an alternating cocycle there, and note that at most one
  vertex, the barycenter, counts. So the norm does not grow. They treat trivial real coefficients and finite
  graphs of countable groups with amenable edge groups. Added here are coefficients in a Hilbert space,
  elementary averages in the place of means, and the use in an infinite tower.
- *The first cocycle, and why it is not a coboundary*, follow an idea of P. Rolli, *Quasi-morphisms on free
  groups*, [arXiv:0911.4234](https://arxiv.org/abs/0911.4234). Proposition 4.2 there gives non-trivial
  classes on free products from bounded functions on the factors, with real coefficients; Corollary 4.3 uses
  a factor of order three. The proof evaluates on long products. Remark (iii) of Section 2 writes the
  construction down for free groups and Hilbert space coefficients, and leaves open whether the classes are
  non-zero. That coboundaries of the vertex groups can become non-trivial classes is explained in
  Remark 4.2 of Bucher et al. For the regular representation we show it for one group, with two standard
  facts: a bounded cocycle in a Hilbert space is a coboundary, and the matrix coefficients tend to zero.
- That the class `C_reg` contains many groups which act on trees or hyperbolic spaces was known long before:
  Monod and Shalom; I. Mineyev, N. Monod and Y. Shalom, *Ideal bicombings for hyperbolic groups and
  applications*, Topology 43 (2004). We do not use their theorems.
- *The tower* is a tower of HNN extensions, the construction of G. Higman, B. H. Neumann and H. Neumann
  (1949), which makes elements conjugate. The normal form of J. L. Britton gives the tree. Both are in
  Mathlib's file on HNN extensions, by Chris Hughes, on which this package rests.
- *Bounded orbits.* That a group cannot act acylindrically and parabolically on a hyperbolic space is a
  part of Osin's Theorem 1.1. The proof here starts from Gromov's four point condition. Its first half says
  that, if no element is loxodromic, `gh` moves a point hardly farther than `g` or `h` does. This is the idea
  of Lemma 3.4 in Osin's paper, which Osin credits to S. Ivanov and A. Olshanskii. The second half, with
  points in the middle of a segment, is similar to Osin's Lemma 3.6, but arranged differently.

Lean 4 and Mathlib carry all of this; the package uses Mathlib's Hilbert spaces, `ℓ²` spaces, weak-*
compactness, direct limits of groups and HNN extensions.

**What we have read.** The papers with an arXiv number, here and above, were read in the parts that are used.
All other works are cited from these papers or from general knowledge, and were not opened.
None of the people named here has seen this work.

## The statement

[`BelegradekQuestion82/Challenge.lean`](BelegradekQuestion82/Challenge.lean) states the result using only
Mathlib and the definitions in that file. The theorem says: there is a group `G` such that

1. `G` is countable and `H²_b(G; ℓ²(G)) ≠ 0` for the real Hilbert space `ℓ²(G)`,
2. the same holds for the complex Hilbert space `ℓ²(G)`,
3. `G` is not acylindrically hyperbolic.

How this differs from the printed question:

- The question does not say whether `ℓ²(G)` is real or complex. One group works for both.
- `H²_b ≠ 0` is written out: some bounded 2-cocycle is not the coboundary of a bounded 1-cochain.
- "Gromov hyperbolic space" means a geodesic metric space with Gromov's inequality for products.
  Belegradek's text does not fix a definition; Osin, from whom it takes the notion, uses geodesic spaces.
- The hyperbolic spaces are taken in the universe of the group. By Osin's Theorem 1.2 a Cayley graph of the
  group can be used, so nothing is lost. That theorem is not proved here.
- The group is not finitely generated, and the theorem does not say so.
  [A later page of the main branch](https://github.com/SauersML/group-approximation/blob/main/research/finitely-generated-torsion-group-in-monod-shalom-class.md)
  gives a written proof that there are finitely generated examples too. It is not formalized and is not part
  of this package, and no human expert has reviewed it.

## The proof

No published theorem is assumed. The steps, with their files:

1. **Cocycles extend over trees** (`Extension.lean`, `WeakLimit.lean`). Let a group act on a tree, and let
   the stabilizers of the edges at a vertex be cyclic. Then a bounded alternating 2-cocycle of the vertex
   group, with values in a Hilbert space on which the whole group acts, extends to the whole group with
   the same bound. One looks at a triple from each vertex: if the first steps to the three points are
   different, one evaluates the cocycle there, averaged over the edge groups. At most one vertex counts.
   A weak limit of the averages is the extension.
2. **The tree of an HNN extension** (`HNNTree.lean`). The first steps are read off reduced words, by
   Britton's lemma.
3. **A tower** (`Tower.lean`). Every countable group embeds into a countable group in which every element
   has finite order or is conjugate to its square: for each element `x` of infinite order one adds a
   letter `t` with `t x t⁻¹ = x²`, and repeats this infinitely often. By step 1 cocycles extend to the
   union, because the bound never grows.
4. **The start** (`Solution.lean`). Take `C * ⟨t⟩` with `C` of order three, and let `G` be the group
   of step 3. The orientation of triples in `ℤ/3`, times a vector of `ℓ²(G)` that is fixed by `C`, is a
   bounded cocycle of `C`. Extend it to `C * ⟨t⟩` and to `G`.
5. **It is not a coboundary** (`Nontrivial.lean`, `Regular.lean`). If it were, one would obtain a bounded
   function that is a sum of many almost orthogonal translates of one non-zero vector along words
   `a t^{n₁} a t^{n₂} …`. This uses that the matrix coefficients of the regular representation tend to
   zero.
6. **`G` is not acylindrically hyperbolic** (`Acylindrical.lean`). If `g` has finite order or is conjugate
   to its square, then the distance from `x` to `gⁿ x` does not grow linearly. An acylindrical action on a
   hyperbolic space in which all elements are like this has bounded orbits. So the limit set is empty.

The first version of the argument is on
[a page of the main branch](https://github.com/SauersML/group-approximation/blob/main/research/monod-shalom-group-without-loxodromics.md).
It has two other groups: a torsion-free simple group in which all non-trivial elements are conjugate, and
the free `ℚ`-group of rank 2. The group in Lean is a variant that needs less theory. It has elements of
order three, and nothing is claimed about its simplicity.

## Checking it

`comparator-belegradek-question-8-2.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed), checks all proofs of the package again in
Lean's kernel and, when the commit message asks for it, runs the complete Palomar preflight.
`BelegradekQuestion82/ModelTests.lean` tries every definition on known examples and is not part of the
statement. One test is not in this package, because it is too long: a group that *is* acylindrically
hyperbolic. For the free group of rank two this is proved, for the same definitions, on the main branch, as
`isAcylindricallyHyperbolic_freeGroup` in `GroupApproximation/MonodShalom/Comparison.lean`.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the page, the Lean files and this text. Two
other AI agents read the written proof on the page and found no error in it; that proof is not word for
word the one in Lean. Another AI agent compared the Lean statement with the printed question and found it
faithful. The AI systems are not named here, at the author's wish. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
